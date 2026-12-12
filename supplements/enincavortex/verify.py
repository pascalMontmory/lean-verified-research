"""Rebuild this supplement with the public verifier, apart from the main release."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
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
    subprocess.run([sys.executable, 'scripts/verify.py', *sys.argv[1:]], cwd=work, check=True)
    if '--preflight-only' not in sys.argv:
        shutil.copytree(work / 'verification', here / 'verification', dirs_exist_ok=True)
