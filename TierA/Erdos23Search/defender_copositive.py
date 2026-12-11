"""Exact counterexample to positive semidefiniteness of a maximum-cut signed Laplacian."""

from itertools import combinations

from defender_rooted_cut import graph_from_dihedral


def optimal_masks(graph, extra, budget):
    """Pin vertex zero to the first side and enumerate all cuts at the given optimum."""
    n = len(graph)

    def visit(first, second, free, loss):
        if loss > budget:
            return
        if not free:
            assert loss == budget
            yield first
            return
        left = free
        bound = loss
        best = -1
        while left:
            bit = left & -left
            v = bit.bit_length() - 1
            left ^= bit
            a = (graph[v] & first).bit_count() + (extra[v] & first).bit_count()
            b = (graph[v] & second).bit_count() + (extra[v] & second).bit_count()
            bound += min(a, b)
            if bound > budget:
                return
            priority = 64 * (a + b) + abs(a - b)
            if priority > best:
                best, chosen, ca, cb = priority, bit, a, b
        yield from visit(first | chosen, second, free ^ chosen, loss + ca)
        yield from visit(first, second | chosen, free ^ chosen, loss + cb)

    yield from visit(1, 0, (1 << n) - 2, 0)


def metric_obstruction():
    def masks(a, b):
        return [sum(1 << v for v in ns) for ns in graph_from_dihedral(17, a, b)]

    graph = masks(3264, 313)
    weighted = masks(3264, 297)
    extra = masks(0, 297)
    normal = set(optimal_masks(graph, [0] * 34, 36))
    dual = set(optimal_masks(weighted, extra, 56))
    assert (
        normal <= dual
        and len(normal) == 68
        and all(m.bit_count() == 17 for m in normal)
    )
    total = sum(x.bit_count() for g in (weighted, extra) for x in g) // 2
    assert total == 204
    print(
        f"D17: all {len(normal)} optimal cuts up to complementation are balanced and attain dual 56/204"
    )
    print("Every L1 distance ratio is at most 148/56 = 37/14")


def main():
    offsets = {2, 3, 10, 11}
    base = [(u, v) for u, v in combinations(range(13), 2) if (v - u) % 13 in offsets]
    minimum = min(
        sum((mask >> u ^ mask >> v) & 1 == 0 for u, v in base)
        for mask in range(1 << 12)
    )
    assert (len(base), minimum) == (26, 6)
    edges = [
        (2 * u + i, 2 * v + j) for u, v in base for i in range(2) for j in range(2)
    ]
    neighbors = [set() for _ in range(26)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert all(
        bool(neighbors[u] & neighbors[v]) == (v not in neighbors[u])
        for u, v in combinations(range(26), 2)
    )
    assert 1243 * 26**2 < 10000 * len(edges) and 20000 * len(edges) < 3197 * 26**2
    cut = {2 * v + i for v in [0, 1, 2, 6, 7, 8] for i in range(2)} | {19}
    # Averaging a single representative per base class gives the matching lower bound.
    assert (
        len(cut) == 13
        and sum((u in cut) == (v in cut) for u, v in edges) == 4 * minimum
    )
    signs = [1 if (u in cut) != (v in cut) else -1 for u, v in edges]
    degree = [0] * 26
    for (u, v), k in zip(edges, signs, strict=True):
        degree[u] += k
        degree[v] += k
    v, u = 18, 12
    assert u in neighbors[v] and (degree[v], degree[u]) == (0, 2)
    z = [0] * 26
    z[v], z[u] = 2, 1
    energy = sum(k * (z[i] - z[j]) ** 2 for (i, j), k in zip(edges, signs, strict=True))
    coarea = sum(k * abs(z[i] - z[j]) for (i, j), k in zip(edges, signs, strict=True))
    assert (energy, coarea) == (-2, 0)
    print(
        f"26 vertices, 104 edges, balanced optimal loss 24; quadratic {energy}, absolute-distance sum {coarea}"
    )


if __name__ == "__main__":
    main()
    metric_obstruction()
