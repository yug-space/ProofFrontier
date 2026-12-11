"""Prepare a disposable pinned Flagmatic checkout for the four-cycle control."""

import argparse
import re
import subprocess
from pathlib import Path

PIN = "439d3e64e02ff044a5e8b2b01937f8d7f36c84b6"


ROOTED_CHECK = """private def swapLast (x : Fin 4) : Fin 4 :=
  if x = 2 then 3 else if x = 3 then 2 else x

private theorem rootPermutations : ∀ f : Fin 4 → Fin 4, Function.Injective f →
    f 0 = 0 → f 1 = 1 → f = id ∨ f = swapLast := by decide +kernel

private def agreesOnEdges (p q : ℕ) (f : Fin 4 → Fin 4) : Prop :=
  ∀ a b : Fin 4, a < b → p.testBit (pairIdx 4 a.val b.val) =
    q.testBit (pairIdx 4 (sort2 (f a) (f b)).1.val (sort2 (f a) (f b)).2.val)

private theorem repDistinct : ∀ p ∈ rreps2_4, ∀ q ∈ rreps2_4,
    (agreesOnEdges p q id ∨ agreesOnEdges p q swapLast) → p = q := by
  unfold agreesOnEdges
  decide +kernel

"""


def prepare(checkout):
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=checkout, text=True
    ).strip()
    if head != PIN:
        raise ValueError(f"Expected upstream revision {PIN}, got {head}")
    # This certificate generates flags on at most four vertices with two roots.
    # Omit only library modules and declarations outside its requirements.
    base = Path("LeanFlagAlgebras/BitMask")
    changes = {}
    for filename, unused in [
        ("RootedAccept.lean", "RCanon3_4"),
        ("RootedHfree.lean", "Canon6"),
    ]:
        path = base / filename
        source = subprocess.check_output(
            ["git", "show", f"HEAD:{path}"], cwd=checkout, text=True
        )
        text = source.replace("import LeanFlagAlgebras.BitMask.Density6\n", "")
        text, count = re.subn(
            rf"^namespace {unused}\n.*?^end {unused}\n",
            "",
            text,
            flags=re.DOTALL | re.MULTILINE,
        )
        if filename == "RootedAccept.lean":
            start = text.index("namespace RCanon2_4") + len("namespace RCanon2_4")
            pos = text.index("  decide +kernel", start)
            text = text[:pos] + text[pos:].replace(
                "  decide +kernel",
                """  intro p hp q hq h
  obtain ⟨f, inj, fixed, edges⟩ := h
  rcases rootPermutations f inj (fixed 0) (fixed 1) with rfl | rfl
  · exact repDistinct p hp q hq (Or.inl edges)
  · exact repDistinct p hp q hq (Or.inr edges)""",
                1,
            )
            text = text[:start] + "\n\n" + ROOTED_CHECK + text[start:]
        if count != 1 or (checkout / path).read_text() not in (source, text):
            raise ValueError(f"Unexpected contents of {path}")
        changes[checkout / path] = text
    for path, text in changes.items():
        if path.read_text() != text:
            path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    prepare(parser.parse_args().checkout)
