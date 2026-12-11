"""Check biased cut extensions on dihedral graphs using exact arithmetic."""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

from defender_rooted_cut import graph_from_dihedral


@dataclass(frozen=True)
class Witness:
    loss_bound: Fraction
    root: int
    positive_overlap: int
    tie: int
    fixed_edges: int
    imbalance: int
    remainder_energy: int
    strength: Fraction


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def extensions(neighbors, split, stop=False):
    """Fix root zero by left translation. Its ordered partner and orientation vary."""
    n = len(neighbors)
    m = sum(ns.bit_count() for ns in neighbors) // 2
    best = None
    for b in range(1, n):
        common = neighbors[0] & neighbors[b]
        subset = common
        while True:
            positive = (neighbors[0] & ~common) | subset
            negative = neighbors[b] & ~subset
            outside = ((1 << n) - 1) & ~(positive | negative)
            fixed_edges = sum(
                (neighbors[u] & negative).bit_count() for u in vertices(positive)
            )
            bias = {
                v: (neighbors[v] & positive).bit_count()
                - (neighbors[v] & negative).bit_count()
                for v in vertices(outside)
            }
            imbalance = sum(map(abs, bias.values()))
            nonzero = sum(1 << v for v, d in bias.items() if d)
            preferred = sum(1 << v for v, d in bias.items() if d < 0)
            for tie in (-1, 0, 1):
                plus = preferred | ((outside & ~nonzero) if tie == 1 else 0)
                minus = (outside if tie else nonzero) ^ plus
                twice = sum((neighbors[v] & plus).bit_count() for v in vertices(plus))
                twice += sum(
                    (neighbors[v] & minus).bit_count() for v in vertices(minus)
                )
                twice -= 2 * sum(
                    (neighbors[v] & minus).bit_count() for v in vertices(plus)
                )
                assert twice % 2 == 0
                energy = twice // 2
                strength = (
                    min(Fraction(1), Fraction(imbalance, 2 * energy))
                    if energy > 0
                    else Fraction(1)
                )
                loss = (
                    m - fixed_edges - strength * imbalance + strength**2 * energy
                ) / 2
                if best is None or loss < best.loss_bound:
                    best = Witness(
                        loss, b, subset, tie, fixed_edges, imbalance, energy, strength
                    )
                    validate(neighbors, best)
                    if stop and 25 * loss <= n * n:
                        return best
            if not split or not subset:
                break
            subset = (subset - 1) & common
    return best


def validate(neighbors, witness):
    """Compute each edge's monochromatic probability from its two endpoint means."""
    b = witness.root
    common = neighbors[0] & neighbors[b]
    plus = (neighbors[0] & ~common) | witness.positive_overlap
    minus = neighbors[b] & ~witness.positive_overlap
    means = []
    for v, ns in enumerate(neighbors):
        if plus >> v & 1:
            assert not ns & plus
            means.append(1)
        elif minus >> v & 1:
            assert not ns & minus
            means.append(-1)
        else:
            bias = (ns & plus).bit_count() - (ns & minus).bit_count()
            sign = -1 if bias > 0 else 1 if bias < 0 else witness.tie
            means.append(witness.strength * sign)
    expected_twice = sum(
        1 + means[u] * means[v]
        for u, ns in enumerate(neighbors)
        for v in vertices(ns)
        if u < v
    )
    assert expected_twice == 2 * witness.loss_bound


def dihedral(r, a, b):
    return [sum(1 << v for v in ns) for ns in graph_from_dihedral(r, a, b)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--catalogue",
        type=Path,
        help="challenger_dihedral.cpp output with --list-maximal",
    )
    args = parser.parse_args()
    for r, a, b, base, refined in ((20, 84560, 15, 58, 52), (19, 1536, 4595, 58, 38)):
        graph = dihedral(r, a, b)
        first = extensions(graph, split=False)
        second = extensions(graph, split=True)
        assert (first.loss_bound, second.loss_bound) == (base, refined)
        print(f"D_{r}, plain {first.loss_bound}, split {second}")
    if args.catalogue:
        counts = Counter()
        for line in args.catalogue.read_text().splitlines():
            if not line.startswith("graph "):
                continue
            r, a, b, opt, _ = map(int, line.split()[1:])
            graph = dihedral(r, a, b)
            first = extensions(graph, split=False, stop=True)
            if 25 * first.loss_bound <= len(graph) ** 2:
                counts["plain"] += 1
                best = first
            else:
                best = extensions(graph, split=True, stop=True)
                if 25 * best.loss_bound <= len(graph) ** 2:
                    counts["split"] += 1
                else:
                    counts["uncovered"] += 1
                    print(f"uncovered {r=} {a=} {b=}, {best}", flush=True)
            assert best.loss_bound >= opt
        print(f"Catalogue: {dict(counts)}")


if __name__ == "__main__":
    main()
