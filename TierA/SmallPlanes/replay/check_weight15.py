#!/usr/bin/env python3
"""Run the published resumable Lean checker on a weight-15 binary LRAT certificate."""

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile

LEAN_VERSION = "4.33.1"
REVISION = "cbc980a934cfcfbd942462c7b6db2e88750e4874"
SOURCES = {
    "Basic": "eba596f276ae5e54c6cf7ad0092dd30513127574c7dc5e4bc5d70ce376d144be",
    "Stream": "6f5b2fb2681bdc02206e2ba2d1c577992e1221937e0e84024337a2c57199f599",
}
FORMULAS = {
    "16595c0f94c486495721e703805c2a4fda2b0c3a5f257976f510912185dfe883": "with blocking clauses",
    "318ae12a5a1b9db48f4ec72fd11441d9d37bb531f1ab3eb837daf396dbd75289": "without blocking clauses",
}
LAKEFILE = """\
name = "Weight15Replay"

[[lean_lib]]
name = "LRATCatcher"

[[lean_exe]]
name = "weight15Replay"
root = "BinaryReplay"
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formula", type=Path, help="archived DIMACS formula")
    parser.add_argument("proof", type=Path, help="binary LRAT from drat-trim -C -L")
    args = parser.parse_args()
    formula = args.formula.resolve(strict=True)
    proof = args.proof.resolve(strict=True)
    digest = hashlib.sha256(formula.read_bytes()).hexdigest()
    if digest not in FORMULAS:
        parser.error(f"unrecognized weight-15 input formula SHA-256 {digest}")
    print(f"Checking the archived formula {FORMULAS[digest]}.", flush=True)

    with tempfile.TemporaryDirectory(prefix="weight15-replay-") as tmp:
        project = Path(tmp)
        (project / "lean-toolchain").write_text(f"leanprover/lean4:v{LEAN_VERSION}\n")
        (project / "lakefile.toml").write_text(LAKEFILE)
        version = subprocess.check_output(["lean", "--version"], cwd=project, text=True)
        if f"version {LEAN_VERSION}," not in version:
            raise SystemExit(f"Expected Lean {LEAN_VERSION}. Found {version.strip()}")
        print(version.strip(), flush=True)
        library = project / "LRATCatcher"
        library.mkdir()
        for name, expected in SOURCES.items():
            source = library / f"{name}.lean"
            url = f"https://raw.githubusercontent.com/leansolving/lrat-catcher/{REVISION}/LRATCatcher/{name}.lean"
            subprocess.run(["curl", "-fsSL", "--retry", "3", url, "-o", source], check=True)
            if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
                raise SystemExit(f"Checksum mismatch for {name}.lean")
        shutil.copy(Path(__file__).with_name("BinaryReplay.lean"), project)
        subprocess.run(["lake", "build", "weight15Replay"], cwd=project, check=True)
        checker = project / ".lake/build/bin/weight15Replay"
        subprocess.run([checker, formula, proof], check=True)


if __name__ == "__main__":
    main()
