"""Exact minimum cut with all vertices outside two adjacent neighbourhoods fixed."""

import argparse
from fractions import Fraction
from pathlib import Path

import numpy as np
from challenger_check import dihedral
from challenger_pentagon import neighbours
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order, maximum_flow


def local_minimum(graph, a, b):
    n = len(graph)
    left, right = graph[a], graph[b]
    whole = (1 << n) - 1
    outside = whole ^ (left | right)
    assert left >> b & 1 and not (left & right)
    assert all(not (graph[u] & left) for u in neighbours(left))
    assert all(not (graph[v] & right) for v in neighbours(right))
    net = np.zeros((n + 2, n + 2), dtype=np.int32)
    s, t = n, n + 1
    for u in neighbours(left):
        net[s, u] = (graph[u] & outside).bit_count()
        for v in neighbours(graph[u] & right):
            net[u, v] = net[v, u] = 1
    for v in neighbours(right):
        net[v, t] = (graph[v] & outside).bit_count()
    capacity = csr_matrix(net)
    flow = maximum_flow(capacity, s, t)
    residual = capacity - flow.flow
    residual.eliminate_zeros()
    reachable = set(
        breadth_first_order(residual, s, directed=True, return_predecessors=False)
    )
    cut = sum(1 << v for v in neighbours(left) if v in reachable)
    cut += sum(1 << v for v in neighbours(right) if v not in reachable)
    inside = sum((graph[v] & outside).bit_count() for v in neighbours(outside)) // 2
    loss = inside + int(flow.flow_value)
    actual = (
        sum(
            (g & (cut if cut >> v & 1 else ~cut)).bit_count()
            for v, g in enumerate(graph)
        )
        // 2
    )
    assert loss == actual
    return loss, cut


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("listing", type=Path)
    args = parser.parse_args()
    worst = (Fraction(-1), None)
    failures = []
    total = 0
    for line in args.listing.read_text().splitlines():
        if not line.startswith("graph "):
            continue
        r, A, B, optimum, _ = map(int, line.split()[1:])
        graph = dihedral(r, A, B)
        # Left translations send the first vertex of any edge to 0.
        results = [local_minimum(graph, 0, b) for b in neighbours(graph[0])]
        loss, side = min(results)
        normalized = Fraction(loss, (2 * r) ** 2)
        assert loss >= optimum
        if normalized > worst[0]:
            worst = (normalized, (r, A, B, optimum, loss, side))
        if 25 * loss > (2 * r) ** 2:
            failures.append((r, A, B, optimum, loss))
        total += 1
    print(f"All {total} maximal representatives checked; {len(failures)} fail.")
    print("Worst", worst)
    print("First failures", failures[:12])


if __name__ == "__main__":
    main()
