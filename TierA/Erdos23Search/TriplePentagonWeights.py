"""Verify an actual integer blow-up and the three product-weight density certificates."""

import json
from fractions import Fraction
from pathlib import Path

from counter_mtf_products import replay
from TriplePentagonObstruction import (
    CASES,
    fraction_bound,
    graph,
    loss,
    restricted_states,
)


def weight_obstruction(states):
    joins = [(0, 2, 0, 0, 0), (0, 2, 0, 0, 0), (5, 0, 5, 0, 0)]
    edges = graph(joins)
    weights = [1, 431, 1, 1, 1, 196, 327, 196, 1, 1, 196, 327, 196, 1, 1]
    products = [weights[u] * weights[v] for u, v in edges]
    alternating = min((loss(mask, edges, products), mask) for mask in states)
    optimum = min((loss(mask, edges, products), mask) for mask in range(1 << 14))
    assert len(edges) == 21 and sum(weights) == 1877 and sum(products) == 693557
    assert alternating[0] == 140926 and optimum == (128187, 5898)
    assert 25 * alternating[0] - sum(weights) ** 2 == 21
    assert 25 * optimum[0] < sum(weights) ** 2
    assert 20000 * sum(products) > 3197 * sum(weights) ** 2
    print(
        "Six joining edges, order, edges, alternating minimum, unrestricted minimum:",
        sum(weights),
        sum(products),
        alternating[0],
        optimum[0],
    )


def leaves(tree):
    if len(tree) == 2:
        yield tree[0]
    else:
        yield from leaves(tree[-2])
        yield from leaves(tree[-1])


def middle_band(states):
    for case in CASES[:2]:
        bound = fraction_bound(case["alternating_primal"], graph(case["joins"]))
        assert bound == case["alternating"] and bound < Fraction(800, 3197)
        assert all(mask in states for mask, _ in case["alternating_primal"])
    tree = json.loads(Path(__file__).with_suffix(".json").read_text())
    for cuts in leaves(tree):
        assert all(mask in states for mask, _ in cuts)
    nodes, num_leaves = replay(15, graph(CASES[2]["joins"]), tree)
    assert (nodes, num_leaves) == (51, 26)
    print(
        "All three previous templates satisfy the middle-band product bound;",
        nodes,
        "comparison-tree nodes and",
        num_leaves,
        "exact cut mixtures for the 35-edge graph.",
    )


def sampled_middle_candidate(states):
    joins = [(10, 0, 9, 2, 20), (10, 5, 16, 5, 16), (10, 16, 5, 0, 5)]
    weights = [
        865,
        1130,
        1311,
        268,
        776,
        724,
        466,
        657,
        466,
        672,
        305,
        841,
        471,
        436,
        612,
    ]
    edges = graph(joins)
    products = [weights[u] * weights[v] for u, v in edges]
    alternate = min(loss(c, edges, products) for c in states)
    free = min(loss(c, edges, products) for c in range(1 << 14))
    assert (sum(weights), sum(products), alternate, free) == (
        10000,
        15980491,
        3614816,
        2932876,
    )
    print(
        "Rounded middle-band search benchmark:",
        sum(weights),
        sum(products),
        alternate,
        free,
    )


if __name__ == "__main__":
    states = restricted_states()
    weight_obstruction(states)
    middle_band(states)
    sampled_middle_candidate(states)
