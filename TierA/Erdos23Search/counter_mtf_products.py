"""Replay case splits certifying the vertex-product cut bounds on two order-18 templates."""

import gzip
import json
from functools import cache
from pathlib import Path

from counter_mtf_barrier import DATA as BARRIERS
from counter_mtf_barrier import read_graph

DATA = Path(__file__).with_suffix(".json.gz")


def proof_terms(n, edges):
    index = {e: k for k, e in enumerate(edges)}

    @cache
    def signs(mask):
        return [
            k for k, (i, j) in enumerate(edges) if ((mask >> i ^ mask >> j) & 1) == 0
        ]

    def extra(i, j, p, q):
        result = []
        for k in range(n):
            a = index.get(tuple(sorted((i, k))))
            b = index.get(tuple(sorted((j, k))))
            if a is not None and b is not None:
                result.append((a, q, b, p))
        return result

    def valid(cuts, prices, rows):
        cost = [0] * len(edges)
        mass = 0
        for mask, weight in cuts:
            assert 0 <= mask < 1 << n and isinstance(weight, int) and weight > 0
            mass += weight
            for k in signs(mask):
                cost[k] += weight
        assert mass > 0
        for h, weight in prices:
            assert 0 <= h < len(rows) and isinstance(weight, int) and weight > 0
            a, q, b, p = rows[h]
            cost[a] -= weight * q
            cost[b] += weight * p
        return 3197 * max(cost) <= 800 * mass

    return extra, valid


def replay(n, edges, tree):
    extra, valid = proof_terms(n, edges)

    def visit(node, rows):
        if len(node) == 2:
            cuts, prices = node
            assert valid(cuts, prices, rows)
            return 1, 1
        i, j, p, q, le, ge = node
        assert 0 <= i < n and 0 <= j < n and i != j and p > 0 and q > 0
        l_nodes, l_leaves = visit(le, rows + extra(i, j, p, q))
        r_nodes, r_leaves = visit(ge, rows + extra(j, i, q, p))
        return 1 + l_nodes + r_nodes, l_leaves + r_leaves

    return visit(tree, [])


def main():
    records = json.loads(gzip.decompress(DATA.read_bytes()))
    expected = {
        e["line"]: e["g6"] for e in json.loads(BARRIERS.read_text()) if e["order"] == 18
    }
    assert len(records) == len(expected) == 2
    for entry in records:
        graph = expected.pop(entry["line"])
        assert graph == entry["g6"]
        n, edges = read_graph(graph)
        nodes, leaves = replay(n, edges, entry["tree"])
        print(
            f"Order {n}, catalogue line {entry['line']}: {nodes} nodes and {leaves} exact cut-mixture leaves."
        )
    assert not expected


if __name__ == "__main__":
    main()
