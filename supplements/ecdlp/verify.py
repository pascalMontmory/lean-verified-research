"""Rebuild this supplement with the public verifier, apart from the main release."""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
args = sys.argv[1:]
check = '--check' in args
if check:
    args.remove('--check')
    if '--preflight-only' in args:
        sys.exit('--check requires a fresh build')
    for src in (here / 'lean').rglob('*.lean'):
        if src.with_suffix('.md').read_text().split('~~~lean\n', 1)[-1] != src.read_text() + '~~~\n':
            sys.exit(f'Stale source companion: {src.name}')

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    shutil.copytree(here / 'lean', work / 'lean')
    (work / 'scripts').mkdir()
    for name in ('verify.py', 'lean_modules.py'):
        shutil.copy2(root / 'scripts' / name, work / 'scripts')
    for name in ('lean-toolchain', 'lake-manifest.json', 'lakefile.lean'):
        shutil.copy2(root / 'lean' / name, work / 'lean')
    cache = root / 'lean/.lake'
    if cache.is_dir():
        (work / 'lean/.lake').symlink_to(cache, target_is_directory=True)
    subprocess.run([sys.executable, 'scripts/verify.py', *args], cwd=work, check=True)
    if check:
        receipt = here / 'verification/latest.json'
        digest = hashlib.sha256(receipt.read_bytes()).hexdigest()
        if digest not in (here / 'REVIEWS.md').read_text():
            sys.exit('Receipt differs from the reviewed snapshot')
        expected = json.loads(receipt.read_text())
        actual = json.loads((work / 'verification/latest.json').read_text())
        for key in ('status', 'exit_code', 'source_hashes', 'lean_version',
                    'dependencies', 'compiled_modules', 'theorem_count', 'module_count', 'axioms'):
            if expected[key] != actual[key]:
                sys.exit(f'Fresh verification differs from published receipt: {key}')
        if (here / 'verification/axioms.txt').read_bytes() != (work / 'verification/axioms.txt').read_bytes():
            sys.exit('Axiom log differs from fresh audit')
        print('PASS: fresh audit agrees with the published supplement')
    elif '--preflight-only' not in args:
        shutil.copytree(work / 'verification', here / 'verification', dirs_exist_ok=True)
