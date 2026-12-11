"""Check the ten target declarations, run Lean, and replay the combined module."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
LAKE = HERE.parent / "TierA" / "LeafBridge"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def interface(text):
    # These ten upstream files have a single main theorem and no private helpers.
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    before, statement = text.split("theorem main :")
    before = before.split("private ")[0]
    return " ".join((before + "theorem main :" + statement.split(":= by", 1)[0]).split())


def run(args, env=None):
    proc = subprocess.run(args, cwd=LAKE, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise SystemExit(proc.stdout)
    return proc.stdout.strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    args = parser.parse_args()
    rows = json.loads((HERE / "sources.json").read_text())
    if len(rows) != 10 or len({r["decl"] for r in rows}) != 10:
        raise SystemExit("Expected ten distinct declarations")
    chunks = ["import Mathlib"]
    receipt = {}
    for row in rows:
        ident = row["id"]
        raw = (HERE / (ident.replace("mo-", "MO") + ".lean")).read_bytes()
        text = raw.decode()
        if digest(interface(text).encode()) != row["interface_sha256"]:
            raise SystemExit(f"Changed target or definitions in {ident}")
        if args.upstream:
            with urllib.request.urlopen(row["raw"], timeout=25) as response:
                source = response.read()
            if digest(source) != row["sha256"] or interface(source.decode()) != interface(text):
                raise SystemExit(f"Source mismatch for {ident}")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|set_option|implemented_by)\b", text):
            raise SystemExit(f"Unexpected proof escape in {ident}")
        if not text.startswith("import Mathlib\n"):
            raise SystemExit(f"Unexpected imports in {ident}")
        chunks.extend(["section", text.removeprefix("import Mathlib\n"), "end"])
        receipt[row["decl"]] = {"proof_file_sha256": digest(raw)}
    lift = (HERE / "CubeLift.lean").read_bytes()
    chunks.extend(["section", lift.decode().removeprefix("import Mathlib\n"), "end"])
    receipt["CubeLift.lift"] = {"proof_file_sha256": digest(lift)}
    with tempfile.TemporaryDirectory() as folder:
        module = "TenChecked"
        src = Path(folder) / (module + ".lean")
        src.write_text("\n".join(chunks) + "\n")
        env = dict(os.environ)
        env["LEAN_PATH"] = folder + os.pathsep + run(["lake", "env", "printenv", "LEAN_PATH"])
        # Upstream MO184230 defines a topology without a reducibility annotation.
        log = run(["lean", "-DwarningAsError=true", "-Dwarn.classDefReducibility=false",
                   "-R", folder, "-o", str(src.with_suffix(".olean")), str(src)], env)
        print(log, flush=True)
        for decl, entry in receipt.items():
            match = re.search(rf"^'{re.escape(decl)}' depends on axioms: \[([^\]]*)\]", log, re.M)
            if not match or not set(match[1].split(", ")).issubset(ALLOWED):
                raise SystemExit(f"Failed axiom check for {decl}")
            entry["axioms"] = match[1].split(", ")
        replay = run(["leanchecker", "--verbose", module], env)
        print(replay, flush=True)
        if module not in replay:
            raise SystemExit("Kernel replay did not name the expected module")
        data = {"lean": run(["lean", "--version"]), "kernel_replay": replay, "targets": {r["decl"]: receipt[r["decl"]] for r in rows},
                "supplement": {"CubeLift.lift": receipt["CubeLift.lift"]}}
        (HERE / "receipt.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
