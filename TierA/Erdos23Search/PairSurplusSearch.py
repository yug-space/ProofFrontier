"""Exact independent-pair surplus, three-coloring and binary-cut replay."""

import argparse
from fractions import Fraction
from itertools import combinations

from PrismOptimizer import from_graph6
from ThreeColorSearch import colorings, monoloss

RECORD = "KpOZKpOIKG_Y"
WEIGHTS = (38, 36, 4, 36, 4, 38, 35, 35, 38, 33, 40, 38)
# Each type weight in the parametric family is a*k+b.
FAMILY = (
    (1, 0),
    (1, 0),
    (0, 1),
    (1, 0),
    (0, 1),
    (1, 0),
    (1, 0),
    (1, 0),
    (1, 1),
    (1, -1),
    (1, 1),
    (1, 1),
)


def independent_sets(n, edges):
    return [
        s for s in range(1 << n) if all(not (s >> i & s >> j & 1) for i, j in edges)
    ]


def edge_coefficient(i, j, s, t):
    # Coefficient of the edge in m minus the pair surplus. When s is
    # independent, this is 0 for S–T, 2 for S–outside, and 1 otherwise.
    if s >> i & 1:
        return 0 if t >> j & 1 else 2
    if s >> j & 1:
        return 0 if t >> i & 1 else 2
    return 1


def check(record, weights):
    n = len(weights)
    if (
        not weights
        or any(type(w) is not int or w < 0 for w in weights)
        or not sum(weights)
    ):
        raise ValueError("Expected nonnegative integer weights of positive total")
    edges = sorted(from_graph6(record, n))
    idx = range(n)
    neighbors = [
        sum(1 << j for j in idx if (min(i, j), max(i, j)) in edges) for i in idx
    ]
    if any(neighbors[i] & neighbors[j] for i, j in edges):
        raise ValueError("The graph contains a triangle")
    proper = list(colorings(n, edges))
    if not proper:
        raise ValueError("The graph has no proper three-coloring")

    independent = independent_sets(n, edges)
    mass = [sum(weights[i] for i in idx if s >> i & 1) for s in range(1 << n)]
    degrees = [mass[t] for t in neighbors]
    edges_total = sum(weights[i] * weights[j] for i, j in edges)
    best = (0, 0, 0)
    pair_count = 0
    for t in independent:
        gains = [weights[i] * (2 * mass[neighbors[i] & t] - degrees[i]) for i in idx]
        for s in independent:
            if s & t:
                continue
            pair_count += 1
            best = max(best, (sum(gains[i] for i in idx if s >> i & 1), s, t))

    # Independent verification by classifying each edge under every disjoint pair.
    penalty = min(
        sum(edge_coefficient(i, j, s, t) * weights[i] * weights[j] for i, j in edges)
        for t in independent
        for s in independent
        if not t & s
    )
    assert penalty == edges_total - best[0]
    optimum = min((monoloss(edges, weights, c), c) for c in range(1 << (n - 1)))
    merge = min(
        monoloss(edges, weights, sum(1 << i for i in idx if c[i] == h))
        for c in proper
        for h in set(c)
    )
    total = sum(weights)
    return {
        "order": total,
        "edges": edges_total,
        "ordered_density": Fraction(2 * edges_total, total**2),
        "proper_partitions": len(proper),
        "independent_sets": len(independent),
        "disjoint_pairs": pair_count,
        "max_surplus": best[0],
        "attaining_masks": best[1:],
        "three_cut_average": Fraction(penalty, 3),
        "threshold": Fraction(total**2, 25),
        "true_minimum": optimum[0],
        "minimizing_cut": optimum[1],
        "best_merge": merge,
    }


def check_family():
    """Use nonnegative polynomial coefficients to verify all integers k ≥ 2."""
    n = len(FAMILY)
    edges = sorted(from_graph6(RECORD, n))
    independent = independent_sets(n, edges)
    core = (0, 1, 3, 5, 6, 7, 8, 9, 10, 11)
    labels = list(combinations(range(5), 2))
    petersen = (0, 7, 1, 5, 3, 9, 6, 2, 8, 4)
    assert all(
        ((core[i], core[j]) in edges)
        == set(labels[petersen[i]]).isdisjoint(labels[petersen[j]])
        for i, j in combinations(range(10), 2)
    )
    polynomials = []
    for i, j in edges:
        a, b = FAMILY[i]
        c, d = FAMILY[j]
        polynomials.append((a * c, a * d + b * c, b * d))
    assert tuple(map(sum, zip(*polynomials))) == (15, 14, -5)
    functions = set()
    for t in independent:
        for s in independent:
            if s & t:
                continue
            multipliers = [edge_coefficient(i, j, s, t) for i, j in edges]
            functions.add(
                tuple(
                    sum(m * x for m, x in zip(multipliers, a))
                    for a in zip(*polynomials)
                )
            )
    target = (12, 10, -4)
    assert target in functions
    for row in functions:
        a, b, c = (x - y for x, y in zip(row, target))
        # Substitute k = 2 + u and check the coefficients of u²,u,1.
        assert min(a, 4 * a + b, 4 * a + 2 * b + c) >= 0
    fixed = check(RECORD, WEIGHTS)
    assert fixed["order"] == 375 and fixed["edges"] == 21316
    assert fixed["max_surplus"] == 4438 and fixed["three_cut_average"] == 5626
    assert fixed["true_minimum"] == 4144 and fixed["best_merge"] == 4654
    print("Checked the 375-vertex witness and the exact pair optimum for every k ≥ 2.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph6", default=RECORD)
    parser.add_argument("--weights", default=",".join(map(str, WEIGHTS)))
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        check_family()
    else:
        for key, value in check(
            args.graph6, tuple(map(int, args.weights.split(",")))
        ).items():
            print(key, value)
