"""Translate the two exact rational witnesses into data for a Lean kernel replay."""

import argparse
import json
from fractions import Fraction
from math import lcm
from pathlib import Path

from clebsch_marginal import WITNESS, histogram
from paired_six import colored_states, first, second


def source():
    graphs = [g for red, g in colored_states() if red == 0]
    keep = [i for i, count in enumerate(histogram(graphs)) if count]
    lines = [
        "import PairedSquare",
        "",
        "namespace Erdos23.ClebschSquare",
        "open Erdos23.PairedSquare",
        "",
    ]
    for name, path in (
        ("sample", WITNESS),
        ("diagonal", WITNESS.with_name("clebsch_diagonal_witness.json")),
    ):
        items = [(k, Fraction(w)) for k, w in json.loads(path.read_text())]
        den = lcm(*(w.denominator for _, w in items))
        lines += [
            "/-- Integer masses on labelled columns after clearing the common denominator. -/",
            f"def {name} : List (Nat × Nat × Nat × Nat) := [",
        ]
        for k, w in items:
            g, j = divmod(k, len(first))
            lines.append(
                f"  ({graphs[keep[g]]}, {2 * int(first[j])}, {2 * int(second[j])}, {int(w * den)}),"
            )
        lines[-1] = lines[-1][:-1] + "]"
        lines.append("")
    lines += [
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 8000000",
        "",
        "theorem negative_square :",
        "    (sample.map (fun (g,a,b,w) ↦ (w : Int) * starScore g a b)).sum < 0 := by",
        "  decide +kernel",
        "",
        "theorem diagonal_counts :",
        "    diagonal.all (fun (_,a,b,w) ↦ a == b && w > 0) = true ∧",
        "    16 * (diagonal.map (fun (g,_,_,w) ↦ w * edges g none)).sum =",
        "      5 * 15 * (diagonal.map (fun (_,_,_,w) ↦ w)).sum ∧",
        "    1000 * (diagonal.map (fun (g,a,_,w) ↦ w * edges g (some a))).sum =",
        "      81 * 15 * (diagonal.map (fun (_,_,_,w) ↦ w)).sum := by",
        "  decide +kernel",
        "",
        "theorem negative_switch :",
        "    (diagonal.map (fun (g,a,_,w) ↦ (w : Int) * fourRootGain g a 2326399113)).sum < 0 := by",
        "  decide +kernel",
        "",
        "#print axioms negative_square",
        "#print axioms diagonal_counts",
        "#print axioms negative_switch",
        "end Erdos23.ClebschSquare",
        "",
    ]
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    path = Path(__file__).resolve().parents[2] / "LeafBridge" / "ClebschSquare.lean"
    if parser.parse_args().check:
        assert path.read_text() == source()
    else:
        path.write_text(source())
