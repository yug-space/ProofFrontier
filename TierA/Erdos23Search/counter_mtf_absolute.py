"""Verify an independent absolute cut bound using quadratic inequalities on order 18."""

import gzip
import itertools
import json
from collections import Counter
from functools import cache
from pathlib import Path

from counter_mtf_barrier import DATA as BARRIERS
from counter_mtf_barrier import read_graph

DATA = Path(__file__).with_suffix(".json.gz")


def verify(graph, roots):
    n, edges = read_graph(graph)
    assert len(roots) == n == 18
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    index = {pair: k for k, pair in enumerate(pairs)}
    scales = [1 if i == j else 2 for i, j in pairs]

    def idx(i, j):
        return index[tuple(sorted((i, j)))]

    # For X_ij=w_i w_j the first row equals the ordered density. All subsequent
    # rows have nonpositive dot product with X on this branch of the proof.
    base = [[(idx(i, j), 2) for i, j in edges]]
    for i, j in itertools.combinations(range(n), 2):
        base.append([(idx(i, i), -1), (idx(j, j), -1), (idx(i, j), 2)])

    @cache
    def cut(mask):
        return [idx(i, j) for i, j in edges if (mask >> i ^ mask >> j) & 1 == 0]

    def extend(rows, order, comparisons):
        rows = rows.copy()
        order = order.copy()
        for comp in comparisons:
            i, j, p, q = comp
            assert 0 <= i < n and 0 <= j < n and i != j and p > 0 and q > 0
            # q*w_i >= p*w_j. Multiply by every nonnegative w_k.
            for k in range(n):
                rows.append([(idx(i, k), -q), (idx(j, k), p)])
            order.append(comp)
            # The product of two nonnegative comparison differences is nonnegative.
            for k, l, r, s in order:
                rows.append(
                    [
                        (idx(i, k), -q * s),
                        (idx(j, l), -p * r),
                        (idx(i, l), q * r),
                        (idx(j, k), p * s),
                    ]
                )
        return rows, order

    def leaf(cuts, prices, rows):
        load = Counter()
        mass = sum(w for _, w in cuts)
        assert mass > 0
        for mask, weight in cuts:
            assert type(weight) is int and weight > 0 and 0 <= mask < 1 << n
            for k in cut(mask):
                load[k] += weight
        density_price = 0
        for row, price in prices:
            assert type(price) is int and price > 0 and 0 <= row < len(rows)
            if row == 0:
                density_price += price
            for k, entry in rows[row]:
                load[k] -= price * entry
        # scale[k] is its coefficient in (sum w)^2. The factor 2 makes all
        # quotients integral and covers both diagonal and off-diagonal pairs.
        upper = max((2 // s) * load[k] for k, s in enumerate(scales))
        assert 10000 * upper + 6394 * density_price <= 800 * mass

    def visit(node, rows, order):
        if len(node) == 2:
            leaf(*node, rows)
            return 1
        i, j, p, q, ge, le = node
        return visit(ge, *extend(rows, order, [(i, j, p, q)])) + visit(
            le, *extend(rows, order, [(j, i, q, p)])
        )

    return sum(
        visit(tree, *extend(base, [], [(i, j, 1, 1) for j in range(n) if j != i]))
        for i, tree in enumerate(roots)
    )


def main():
    graph = next(
        e["g6"] for e in json.loads(BARRIERS.read_text()) if e["line"] == 613321
    )
    cert = json.loads(gzip.decompress(DATA.read_bytes()))
    assert cert["g6"] == graph
    leaves = verify(graph, cert["roots"])
    print(
        f"Order 18, line 613321: absolute one-twenty-fifth bound verified at {leaves} leaves."
    )


if __name__ == "__main__":
    main()
