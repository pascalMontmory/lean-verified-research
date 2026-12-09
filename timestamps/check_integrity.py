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


def main():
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
