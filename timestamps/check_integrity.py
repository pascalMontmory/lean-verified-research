#!/usr/bin/env python3
"""Check immutable manifest bytes and the exact source subset they commit to.

This verifies file integrity, not Bitcoin chain membership or Securaw signatures.
"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked(name):
    path = (ROOT / name).resolve()
    if not path.is_relative_to(ROOT) or not path.is_file():
        raise ValueError('Invalid or missing public file: ' + name)
    return path


def check_release():
    """Bind the current Lean inventory to its detached OTS receipt."""
    manifest = checked('provenance/publication-manifest.json')
    data = json.loads(manifest.read_text())
    directory = 'timestamps/releases/v' + data['version']
    if checked(directory + '/manifest.json').read_bytes() != manifest.read_bytes():
        raise ValueError('Release manifest differs from the publication manifest')
    receipt = checked(directory + '/manifest.json.ots').read_bytes()
    # OpenTimestamps detached file magic, version 1 and SHA-256 tag.
    header = bytes.fromhex('004f70656e54696d657374616d7073000050726f6f6600bf89e2e884e892940108')
    if not receipt.startswith(header + hashlib.sha256(manifest.read_bytes()).digest()):
        raise ValueError('Unexpected detached timestamp header or digest')
    for section in ('source_sha256', 'metadata_sha256'):
        for name, digest in data[section].items():
            if sha(checked(name)) != digest:
                raise ValueError('Release hash mismatch for ' + name)
    sources = {p.relative_to(ROOT).as_posix() for p in (ROOT / 'lean').rglob('*.lean')
               if '.lake' not in p.parts}
    if sources != set(data['source_sha256']):
        raise ValueError('Incomplete Lean inventory')
    print('Release', data['version'], 'manifest and OTS digest match (no chain check)')


def main():
    check_release()
    index = json.loads((ROOT / 'timestamps/index.json').read_text())
    total = set()
    for item in index['items']:
        base = item['directory']
        manifest_path = checked(base + '/manifest.json')
        if sha(manifest_path) != item['manifest_sha256']:
            raise ValueError('Immutable manifest changed')
        manifest = json.loads(manifest_path.read_text())
        files = manifest.get('files', manifest.get('collection', {}).get('source_hashes', {}))
        for name in item['matching_public_files']:
            if sha(checked(name)) != files[name]:
                raise ValueError('Public source no longer matches timestamp: ' + name)
            total.add(name)
        certificate = ROOT / base / 'certificate.json'
        if certificate.is_file():
            value = json.loads(certificate.read_text())
            identifier = value.pop('id')
            canonical = (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')) + '\n').encode()
            if identifier != 'janus-cert-' + hashlib.sha256(canonical).hexdigest():
                raise ValueError('Certificate identity mismatch')
            if value['scientific_manifest_sha256'] != item['manifest_sha256']:
                raise ValueError('Certificate refers to a different manifest')
        print(item['kind'], item['manifest_sha256'], len(item['matching_public_files']), 'matching public files')
    print('PASS:', len(index['items']), 'manifests;', len(total), 'distinct matching files')


if __name__ == '__main__':
    main()
