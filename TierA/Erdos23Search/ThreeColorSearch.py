"""Compare class-restricted binary cuts across all proper three-colorings."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial

from PrismOptimizer import from_graph6
from PrismSeparation import RECORD

CYCLE = (0, 4, 8, 1, 5, 9)
SMALL_WEIGHTS = (4, 8, 1, 1, 8, 5, 1, 1, 5, 7, 1)
METHODS = ("unrestricted", "one_pinned", "two_opposite", "merge")


def colorings(n, edges):
    """Give each proper partition one canonical ordering of its nonempty classes."""
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    order = sorted(range(n), key=lambda v: -len(neighbors[v]))
    c = [-1] * n

    def extend(k, used):
        if k == n:
            yield tuple(c)
            return
        v = order[k]
        blocked = {c[j] for j in neighbors[v]}
        for h in range(min(3, used + 1)):
            if h not in blocked:
                c[v] = h
                yield from extend(k + 1, max(used, h + 1))
                c[v] = -1

    yield from extend(0, 0)


def classes(coloring):
    return tuple(
        sum(1 << i for i, v in enumerate(coloring) if v == c) for c in range(3)
    )


def monoloss(edges, weights, mask):
    return sum(
        weights[i] * weights[j] for i, j in edges if (mask >> i ^ mask >> j) & 1 == 0
    )


def restrictions(sets, mask):
    fixed = [s for s in sets if s and mask & s in (0, s)]
    one = bool(fixed)
    opposite = any(bool(mask & a) != bool(mask & b) for a, b in combinations(fixed, 2))
    merged = len(fixed) == sum(bool(s) for s in sets)
    return one, opposite, merged


def minflow(capacities, source, sink):
    residual = [defaultdict(int, row) for row in capacities]
    total = 0
    while True:
        previous = {source: None}
        queue = [source]
        for v in queue:
            if v == sink:
                break
            for j, cap in residual[v].items():
                if cap and j not in previous:
                    previous[j] = v
                    queue.append(j)
        if sink not in previous:
            return total
        edges = []
        v = sink
        while v != source:
            u = previous[v]
            edges.append((u, v))
            v = u
        amount = min(residual[u][v] for u, v in edges)
        for u, v in edges:
            residual[u][v] -= amount
            residual[v][u] += amount
        total += amount


def pinned_flow(edges, weights, colors, pinned):
    """After reversing one unpinned class's binary labels, all pair costs are cut capacities."""
    n = len(weights)
    source, sink = n, n + 1
    cap = [defaultdict(int) for _ in range(n + 2)]
    other = [h for h in range(3) if h != pinned]
    for i, j in edges:
        cost = weights[i] * weights[j]
        if colors[j] == pinned:
            i, j = j, i
        if colors[i] == pinned:
            if colors[j] == other[0]:
                cap[source][j] += cost
            else:
                cap[j][sink] += cost
        else:
            cap[i][j] += cost
            cap[j][i] += cost
    return minflow(cap, source, sink)


def best_extension(edges, weights, colors, free):
    by_color = [[0, 0, 0] for _ in weights]
    for i, j in edges:
        by_color[i][colors[j]] += weights[j]
        by_color[j][colors[i]] += weights[i]
    a, b = (h for h in range(3) if h != free)
    return sum(
        weights[i] * min(by_color[i][a], by_color[i][b])
        for i in range(len(weights))
        if colors[i] == free
    )


def search(weights, edges):
    n = len(weights)
    if n == 0 or any(type(v) is not int or v < 0 for v in weights) or sum(weights) == 0:
        raise ValueError("Expected nonnegative integer weights of positive total")
    edges = tuple(sorted({tuple(sorted(e)) for e in edges}))
    if any(not 0 <= i < j < n for i, j in edges):
        raise ValueError("Expected a loop-free simple graph")
    partitions = list(colorings(n, edges))
    if not partitions:
        raise ValueError("The graph has no proper three-coloring")
    cuts = [(monoloss(edges, weights, mask), mask) for mask in range(1 << (n - 1))]
    winners = {"unrestricted": (*min(cuts), None)}
    for c in partitions:
        groups = classes(c)
        minima = [None] * 3
        for loss, mask in cuts:
            for i, ok in enumerate(restrictions(groups, mask)):
                if ok and (minima[i] is None or (loss, mask) < minima[i]):
                    minima[i] = (loss, mask)
        flow = min(pinned_flow(edges, weights, c, h) for h in set(c))
        assert flow == minima[0][0]
        if len(set(c)) == 3:
            assert (
                min(best_extension(edges, weights, c, h) for h in range(3))
                == minima[1][0]
            )
        for name, pair in zip(METHODS[1:], minima):
            if pair is not None and (name not in winners or (*pair, c) < winners[name]):
                winners[name] = (*pair, c)
    W = sum(weights)
    mass = sum(weights[i] * weights[j] for i, j in edges)
    return {
        "order": W,
        "edge_mass": mass,
        "density": Fraction(2 * mass, W**2),
        "threshold": Fraction(W**2, 25),
        "proper_labeled_colorings": sum(
            factorial(3) // factorial(3 - len(set(c))) for c in partitions
        ),
        "cuts": {
            k: {"loss": v[0], "mask": v[1], "proper_coloring": v[2]}
            for k, v in winners.items()
        },
    }


def check_family():
    edges = tuple(sorted(from_graph6(RECORD, 11)))
    partitions = list(colorings(11, edges))
    assert len(partitions) == 6 and all(len(set(c)) == 3 for c in partitions)
    assert all(
        c[0] == c[1] and c[4] == c[5] and c[8] == c[9] and len({c[0], c[4], c[8]}) == 3
        for c in partitions
    )
    assert all(
        tuple(sorted((i, j))) in edges for i, j in zip(CYCLE, CYCLE[1:] + CYCLE[:1])
    )
    groups = [classes(c) for c in partitions]
    # On the six-cycle use alternating masses k and 2k. All other masses are one.
    scale = {i: 1 + (j % 2) for j, i in enumerate(CYCLE)}
    coefficients = []
    for i, j in edges:
        if i in scale and j in scale:
            coefficients.append((scale[i] * scale[j], 0, 0))
        elif i in scale or j in scale:
            coefficients.append((0, scale.get(i, scale.get(j)), 0))
        else:
            coefficients.append((0, 0, 1))
    assert tuple(map(sum, zip(*coefficients))) == (12, 15, 5)
    cases = [set() for _ in METHODS]
    for m in range(1 << 10):
        p = tuple(
            sum(
                t[h]
                for e, t in zip(edges, coefficients)
                if (m >> e[0] ^ m >> e[1]) & 1 == 0
            )
            for h in range(3)
        )
        cases[0].add(p)
        for sets in groups:
            for i, ok in enumerate(restrictions(sets, m), 1):
                if ok:
                    cases[i].add(p)
    for rows, poly, base in zip(
        cases, [(0, 5, 5), (4, 0, 1), (4, 0, 1), (4, 3, 1)], [2, 1, 1, 1]
    ):
        assert poly in rows
        for row in rows:
            a, b, c = (x - y for x, y in zip(row, poly))
            # Nonnegative coefficients after substituting k = base + t, t ≥ 0.
            assert min(a, 2 * a * base + b, a * base**2 + b * base + c) >= 0
    small = search(SMALL_WEIGHTS, edges)
    assert [small["cuts"][name]["loss"] for name in METHODS] == [28, 71, 71, 85]
    assert small["density"] == Fraction(281, 882)
    # The lower bound on the 42-vertex example even survives removing every
    # class restriction except one same-shore constraint on opposite vertices.
    for a, b in ((0, 1), (4, 5), (8, 9)):
        assert (
            min(
                monoloss(edges, SMALL_WEIGHTS, m)
                for m in range(1 << 10)
                if (m >> a ^ m >> b) & 1 == 0
            )
            == 71
        )
    print(
        "Verified 36 labeled colorings, all 1,024 cuts up to reversal, exact flow minima and all k in the blowup family."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph6", default=RECORD)
    parser.add_argument("--weights", default=",".join(map(str, SMALL_WEIGHTS)))
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        check_family()
        return
    w = [int(i) for i in args.weights.split(",")]
    print(
        json.dumps(search(w, from_graph6(args.graph6, len(w))), default=str, indent=2)
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
