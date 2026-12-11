"""Exact uniform-weight tests of the independent-pair criterion on a graph6 census."""
import argparse
from collections import Counter
from pathlib import Path
from random import Random
from fractions import Fraction
from itertools import product

from WeightedCoreCensus import decode


def maximal_independent_sets(rows):
    full = (1 << len(rows)) - 1
    complement = [full ^ row ^ (1 << v) for v, row in enumerate(rows)]

    def visit(mask, todo, done):
        if not (todo or done):
            yield mask
            return
        pivot = ((todo | done) & -(todo | done)).bit_length() - 1
        candidates = todo & ~complement[pivot]
        while candidates:
            bit = candidates & -candidates
            v = bit.bit_length() - 1
            yield from visit(mask | bit, todo & complement[v], done & complement[v])
            candidates ^= bit
            todo ^= bit
            done |= bit

    return list(visit(0, full, 0))


def bipartite_remainder(rows, deleted):
    unseen = ((1 << len(rows)) - 1) ^ deleted
    classes = [0, 0]
    while unseen:
        frontier = unseen & -unseen
        side = 0
        while frontier:
            classes[side] |= frontier
            unseen &= ~frontier
            following = 0
            while frontier:
                bit = frontier & -frontier
                frontier ^= bit
                following |= rows[bit.bit_length() - 1]
            if following & classes[side]:
                return False
            frontier = following & unseen
            side ^= 1
    return True


def surplus(rows, sets, weights=None):
    best = 0
    if weights is None:
        degrees = [r.bit_count() for r in rows]
    else:
        def mass(mask):
            return sum(w for v, w in enumerate(weights) if mask >> v & 1)

        degrees = [mass(r) for r in rows]
    for target in sets:
        if weights is None:
            gains = [max(0, 2*(r & target).bit_count()-deg) for r, deg in zip(rows, degrees)]
        else:
            gains = [w*max(0, 2*mass(r & target)-deg)
                     for w, r, deg in zip(weights, rows, degrees)]
        for source in sets:
            total = sum(g for v, g in enumerate(gains) if (source >> v) & 1)
            best = max(total, best)
    return best


def assess_weights(path, stride, repeats):
    rng = Random(493)
    counts = Counter()
    for index, line in enumerate(path.read_text().splitlines(), start=1):
        if (index-1) % stride:
            continue
        rows, edges = decode(line)
        sets = maximal_independent_sets(rows)
        if not any(bipartite_remainder(rows, s) for s in sets):
            continue
        for _ in range(repeats):
            w = [rng.randint(1, 30) for _ in rows]
            n = sum(w)
            m = sum(w[u]*w[v] for u, v in edges)
            if 2486*n*n < 20000*m < 3197*n*n:
                counts["middle"] += 1
                bound = (m - surplus(rows, sets, w))//3
                if 25*bound <= n*n:
                    counts["pair"] += 1
                elif counts["middle"] - counts["pair"] <= 5:
                    print("Unresolved weighted row", index, w, bound)
    print(dict(counts))


def small_orbits():
    """Check all labeled orbit sizes for quotients of order at most twelve."""
    checked = 0
    for q in range(2, 13):
        for sizes in product(range(1, q+1), repeat=3):
            if sum(sizes) > q+1:
                continue
            caps = [Fraction(3*q, 25*s) for s in sizes]
            total = sum(caps)
            star_cost = Fraction(3*q-2, 9*q)
            star = max(0, (1-total)*Fraction(3*q, 2))
            colors = ([c/total for c in caps] if total >= 1 else
                      [c-star*star_cost for c in caps])
            assert min(colors+[star]) >= 0 and sum(colors)+star == 1
            assert all((color+star*star_cost)*s <= Fraction(3*q, 25)
                       for color, s in zip(colors, sizes))
            checked += 1
    print(f"Exact rational mixtures for {checked} labeled size triples")


def product_checks():
    """Check an in-band product, the four-cycle regression, and a symmetric in-band lift."""
    rows = []
    for c, i in product(range(3), range(5)):
        rows.append(sum(1 << (5*d+j) for d, j in product(range(3), range(5))
                        if c != d and (i-j) % 5 in (1, 4)))
    n = len(rows)
    edge_count = sum(r.bit_count() for r in rows)//2
    assert (n, edge_count) == (15, 30)
    p4 = sum(rows[i].bit_count()*rows[j].bit_count() for i in range(n)
             for j in range(n) if rows[i] >> j & 1)
    c4 = sum((s & t).bit_count()**2 for s in rows for t in rows)
    assert (p4, c4) == (960, 540)
    d = 2*edge_count
    ranked = Fraction(d*d+2*p4-4*c4, 3*d)
    assert ranked == Fraction(56, 3) and ranked > Fraction(2*n*n, 25)
    sets = maximal_independent_sets(rows)
    gain = surplus(rows, sets)
    assert Fraction(edge_count-gain, 3) <= Fraction(n*n, 25)
    print(f"K3 × C5: pair surplus {gain}; ordered moment bound {ranked}, target 18")
    # For the 14-regular, 150-vertex K3 × Hoffman–Singleton product,
    # duplicate both endpoints of an edge 126 times. The singleton source
    # and its whole neighborhood already certify the weighted target.
    mass, edges = 150+252, 1050+252*14+126**2
    root_gain = 127*(14+126)
    assert 2486*mass**2 < 20000*edges < 3197*mass**2
    assert 25*(edges-root_gain) <= 3*mass**2
    print(f"Weighted Hoffman–Singleton product: mass {mass}, edges {edges}, root gain {root_gain}")
    # Z/13, A=0..6, B=0..1, C=8..12, weights 5, 5, 1.
    assert {(a+b)%13 for a in range(7) for b in range(2)}.isdisjoint(range(8, 13))
    mass, edges = 13*11, 13*(7*25+2*5+5*5)
    assert 2486*mass**2 < 20000*edges < 3197*mass**2
    print(f"Prime cyclic orbit example: mass {mass}, edges {edges}, isolating cut loses 130")


def assess(path, stride):
    counts = Counter()
    failures = []
    for index, line in enumerate(path.read_text().splitlines(), start=1):
        if (index-1) % stride:
            continue
        counts["sample"] += 1
        rows, edges = decode(line)
        n, m = len(rows), len(edges)
        if not 2486*n*n < 20000*m < 3197*n*n:
            continue
        counts["middle"] += 1
        sets = maximal_independent_sets(rows)
        if not any(bipartite_remainder(rows, s) for s in sets):
            continue
        counts["three_colored"] += 1
        raw = m//3
        star = (m - max(r.bit_count() for r in rows))//3
        numerator = m - surplus(rows, sets)
        best = numerator//3
        counts["pair_without_rounding"] += 25*numerator <= 3*n*n
        assert best <= star <= raw
        for name, bound in [("color", raw), ("star", star), ("pair", best)]:
            if 25*bound <= n*n:
                counts[name] += 1
        if 25*best > n*n:
            failures.append((index, m, best, line))
    print(dict(counts))
    print("First unresolved rows:", failures[:5])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, nargs="?")
    parser.add_argument("--stride", type=int, default=97)
    parser.add_argument("--weights", type=int, default=0,
                        help="number of seed-493 weight samples per three-colorable graph")
    args = parser.parse_args()
    if args.catalogue is None:
        small_orbits()
        product_checks()
    elif args.weights:
        assess_weights(args.catalogue, args.stride, args.weights)
    else:
        assess(args.catalogue, args.stride)
