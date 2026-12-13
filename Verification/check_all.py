"""Check the release files, independently reproduce the computations and
optionally run Lean. Execute from any directory with Python 3.11 or newer.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "Proof"
VERIFY = ROOT / "Verification"
SCRIPTS = ['examples']


def hashes():
    entries = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    found = set()
    for entry in entries:
        expected, name = entry.split("  ", 1)
        path = (ROOT / name).resolve()
        if path in found or not path.is_relative_to(ROOT):
            raise ValueError(f"Invalid path: {name}")
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Checksum mismatch: {name}")
        found.add(path)
    print(f"SHA-256 verified for {len(entries)} release files.", flush=True)


def audit(data):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    names = [s.split()[-1] for s in (PROOF / "Audit.lean").read_text(encoding="utf-8").splitlines()
             if s.startswith("#print axioms ")]
    lines = data.splitlines()
    if not names or len(lines) != len(names):
        raise ValueError(data)
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        pattern = "'" + re.escape(name) + r"' depends on axioms: \[(.+)\]"
        m = re.fullmatch(pattern, line)
        if m is None or not set(m.group(1).split(", ")).issubset(allowed):
            raise ValueError(line)
    return len(lines)


def logs():
    build = (VERIFY / "clean_build.log").read_text(encoding="utf-8")
    if not build.rstrip().splitlines()[-1].startswith("Build completed successfully"):
        raise ValueError("Incomplete build log")
    n = audit((VERIFY / "clean_audit.log").read_text(encoding="utf-8"))
    replay = (VERIFY / "clean_replay.log").read_text(encoding="utf-8").splitlines()
    modules = {f"replaying Spread.{p.stem}" for p in (PROOF / "Spread").glob("*.lean")}
    if (not modules or len(replay) != len(modules)+1 or set(replay[:-1]) != modules or
            replay[-1] != "Kernel replay completed."):
        raise ValueError("The recorded replay and local modules do not match.")
    print(f"Recorded Lean results cover {n} audited declarations and {len(modules)} modules.",
          flush=True)


def lean(replay):
    subprocess.run(["lake", "build"], cwd=PROOF, check=True)
    p = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=PROOF, check=True,
                       stdout=subprocess.PIPE, encoding="utf-8")
    count = audit(p.stdout)
    print(f"Fresh axiom audit passed for {count} declarations.", flush=True)
    if replay:
        subprocess.run(["bash", "replay.sh"], cwd=PROOF, check=True)


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O to enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="Also build and audit with Lean.")
    parser.add_argument("--replay", action="store_true", help="Also build, audit and run leanchecker.")
    args = parser.parse_args()
    hashes()
    logs()
    for script in SCRIPTS:
        print(f"\n--- {script}.py ---", flush=True)
        subprocess.run([sys.executable, "-B", "-E", script+".py"], cwd=VERIFY, check=True)
    if args.lean or args.replay:
        lean(args.replay)
    else:
        print("To repeat the formal build and kernel checks, use --replay.")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
