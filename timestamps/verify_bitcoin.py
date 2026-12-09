#!/usr/bin/env python3
"""Direct manifest timestamps and verification without any Eninca endpoint."""
import argparse
import datetime as dt
import hashlib
import io
import fcntl
import json
from pathlib import Path
import subprocess
import sys
from urllib.request import urlopen
from urllib.parse import urlsplit

EXPLORERS=('https://blockstream.info/api','https://mempool.space/api')
VENV=Path(sys.executable).absolute().parent.parent


def digest(raw):return hashlib.sha256(raw).hexdigest()


def fetch(url,limit=1000):
    with urlopen(url,timeout=15) as response:
        if urlsplit(response.geturl()).hostname!=urlsplit(url).hostname:raise ValueError('Unexpected Bitcoin provider redirect')
        raw=response.read(limit+1)
    if len(raw)>limit:raise ValueError('Oversized Bitcoin response')
    return raw.decode().strip()


def verify(manifest,receipt,request=fetch,expected_digest=None):
    # These public libraries are pinned by the installation receipt in the ZIP.
    from opentimestamps.core.timestamp import DetachedTimestampFile
    from opentimestamps.core.serialize import StreamDeserializationContext
    from opentimestamps.core.notary import BitcoinBlockHeaderAttestation
    from opentimestamps.core.op import OpSHA256
    from bitcoin.core import CBlockHeader
    receipt=Path(receipt)
    raw=receipt.read_bytes()
    proof=DetachedTimestampFile.deserialize(StreamDeserializationContext(io.BytesIO(raw)))
    if not isinstance(proof.file_hash_op,OpSHA256):raise ValueError('Expected a SHA-256 timestamp')
    expected=bytes.fromhex(expected_digest) if expected_digest is not None else hashlib.sha256(Path(manifest).read_bytes()).digest()
    if len(expected)!=32:raise ValueError('Expected a 32-byte SHA-256 digest')
    if proof.file_digest!=expected:raise ValueError('OTS receipt does not commit to this manifest')
    result={'state':'bitcoin_pending','committed_digest':expected.hex(),'receipt_sha256':digest(raw),
        'commitment_kind':'digest supplied explicitly; not a file-hash verification' if expected_digest else 'sha256 of manifest bytes',
        'checked_at':dt.datetime.now(dt.timezone.utc).isoformat(),'eninca_endpoints_used':False,
        'verification_backend':'Two independent public Bitcoin explorers; not a self-operated full node.',
        'bitcoin_attestations':[]}
    for commitment,attestation in proof.timestamp.all_attestations():
        if not isinstance(attestation,BitcoinBlockHeaderAttestation):continue
        headers=[];hashes=[]
        for base in EXPLORERS:
            block_hash=request(base+'/block-height/'+str(attestation.height))
            if len(block_hash)!=64:raise ValueError('Invalid Bitcoin block hash')
            raw_header=bytes.fromhex(request(base+'/block/'+block_hash+'/header'))
            if len(raw_header)!=80:raise ValueError('Invalid Bitcoin block header')
            actual=hashlib.sha256(hashlib.sha256(raw_header).digest()).digest()[::-1].hex()
            if actual!=block_hash:raise ValueError('Bitcoin block hash mismatch')
            header=CBlockHeader.deserialize(raw_header)
            bits=header.nBits;exponent=bits>>24;mantissa=bits & 0x7fffff
            target=(mantissa << (8*(exponent-3))) if exponent>=3 else (mantissa >> (8*(3-exponent)))
            if bits & 0x800000 or target<=0 or target>(0xffff << (8*(0x1d-3))) or int(actual,16)>target:
                raise ValueError('Invalid Bitcoin proof of work')
            attestation.verify_against_blockheader(commitment,header)
            headers.append(raw_header.hex());hashes.append(block_hash)
        if len(set(headers))!=1:raise ValueError('Bitcoin explorers disagree')
        result['bitcoin_attestations'].append({'height':attestation.height,'block_hash':hashes[0],
            'header_hex':headers[0],'timestamp_utc':dt.datetime.fromtimestamp(header.nTime,dt.timezone.utc).isoformat(),
            'sources':list(EXPLORERS)})
    if result['bitcoin_attestations']:result['state']='bitcoin_confirmed'
    return result


def update(directory):
    directory=Path(directory).resolve();manifest=directory/'manifest.json';receipt=directory/'manifest.json.ots'
    with (directory/'.direct.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        return update_locked(directory,manifest,receipt)


def update_locked(directory,manifest,receipt):
    cache=directory.parent/'ots-cache';cache.mkdir(parents=True,exist_ok=True)
    action='upgrade' if receipt.exists() else 'stamp'
    target=receipt if receipt.exists() else manifest
    execution=subprocess.run([str(VENV/'bin/ots'),'--cache',str(cache),action,str(target)],
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=75)
    if not receipt.is_file():raise ValueError('Direct OpenTimestamps receipt not available')
    result=verify(manifest,receipt)
    result['upgrade_exit_code']=execution.returncode
    temporary=directory/'direct-verification.tmp';temporary.write_text(json.dumps(result,indent=2)+'\n');temporary.replace(directory/'direct-verification.json')
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update',type=Path);parser.add_argument('--manifest',type=Path)
    parser.add_argument('--receipt',type=Path);parser.add_argument('--output',type=Path)
    parser.add_argument('--digest',help='Expected committed digest, for a TimeChain block OTS receipt; not a direct manifest timestamp')
    args=parser.parse_args()
    try:
        if args.digest and args.manifest:raise ValueError('Choose --manifest or --digest')
        result=update(args.update) if args.update else verify(args.manifest,args.receipt,expected_digest=args.digest)
        output=json.dumps(result,indent=2)+'\n'
        if args.output:args.output.write_text(output)
        print(output,end='')
    except Exception as exc:print(str(exc),file=sys.stderr);raise SystemExit(1)
