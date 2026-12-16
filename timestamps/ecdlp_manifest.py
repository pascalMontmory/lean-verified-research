"""Reproduce the ECDLP snapshot from immutable public Git objects."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REV = "286628795789b1c82ffa25890097d7aeac23d00a"
DEST = ROOT / "timestamps/releases/ecdlp-2866287/manifest.json"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def read(path):
    return git("show", REV + ":" + path)


def build():
    files = set(git("ls-tree", "-r", "--name-only", REV, "supplements/ecdlp",
                    "lean/ECDLP", "docs/ecdlp-obstructions.md").decode().splitlines())
    files.update(["lean/" + name for name in (
        "Audit.lean", "ECDLP.lean", "declarations.json", "programs.json",
        "lake-manifest.json", "lean-toolchain", "lakefile.lean")])
    files.update(["scripts/verify.py", "scripts/lean_modules.py", "verification/latest.json",
                  "verification/axioms.txt", "verification/build.log"])
    hashes = {path: hashlib.sha256(read(path)).hexdigest() for path in sorted(files)}
    modules = {}
    names = set()
    for prefix, expected in [("", 17), ("supplements/ecdlp/", 27)]:
        audit = json.loads(read(prefix + "verification/latest.json"))
        if audit["status"] != "passed" or audit["exit_code"] != 0:
            raise ValueError("Missing successful verification")
        before = len(names)
        for group in json.loads(read(prefix + "lean/declarations.json"))["groups"]:
            if not group["file"].startswith("lean/ECDLP/"):
                continue
            path = prefix + group["file"]
            if audit["source_hashes"][group["file"]] != hashes[path]:
                raise ValueError(path)
            modules[path] = group["declarations"]
            for name in group["declarations"]:
                if name in names or name not in audit["axioms"]:
                    raise ValueError(name)
                names.add(name)
        if len(names) - before != expected:
            raise ValueError("Unexpected theorem count")
    return (json.dumps(dict(schema="public-lean-ecdlp-v1", commit=REV,
                            repository="https://github.com/pascalMontmory/lean-verified-research",
                            theorem_count=len(names), declarations=modules, sha256=hashes),
                       sort_keys=True, indent=2) + "\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--create", action="store_true")
    args = parser.parse_args()
    data = build()
    if args.create:
        with DEST.open("xb") as target:
            target.write(data)
    if data != DEST.read_bytes():
        raise SystemExit("Manifest differs from the pinned revision")
    print(hashlib.sha256(data).hexdigest(), DEST.name)
