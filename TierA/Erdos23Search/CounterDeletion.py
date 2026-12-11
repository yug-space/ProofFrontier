"""Check fixed-increment obstructions and slack-aware repair by exact cut enumeration."""

from collections import Counter
from itertools import combinations


def circulant(n, steps):
    return [{(i + j) % n for j in steps} for i in range(n)]


def edges_of(graph):
    for i, j in combinations(range(len(graph)), 2):
        assert (i in graph[j]) == (j in graph[i])
        if j in graph[i]:
            assert graph[i].isdisjoint(graph[j])
            yield i, j


def independent_sets(graph):
    def extend(chosen, available):
        for j, v in enumerate(available):
            new = chosen + [v]
            yield new
            yield from extend(new, [u for u in available[j + 1 :] if u not in graph[v]])

    yield from extend([], list(range(len(graph))))


def profile(graph, edges, removed, weights):
    """Minimize (outside loss, best added loss) lexicographically over exterior cuts."""
    outside = sorted(set(range(len(graph))).difference(removed))
    positions = {v: i for i, v in enumerate(outside)}
    kept_edges = [
        (positions[i], positions[j], weights[i] * weights[j])
        for i, j in edges
        if i in positions and j in positions
    ]
    border = [[(positions[u], weights[u]) for u in graph[v]] for v in removed]
    totals = [sum(weight for _, weight in neighbors) for neighbors in border]
    best = (sum(weights) ** 2 + 1, 0)
    for c in range(1 << max(0, len(outside) - 1)):
        external = sum(w for i, j, w in kept_edges if ((c >> i ^ c >> j) & 1) == 0)
        if external > best[0]:
            continue
        added = 0
        for v, neighbors, total in zip(removed, border, totals):
            side = sum(weight for i, weight in neighbors if c >> i & 1)
            added += weights[v] * min(side, total - side)
        best = min(best, (external, added))
    return best


def all_profiles(graph, weights):
    edges = list(edges_of(graph))
    whole = profile(graph, edges, [], weights)[0]
    result = [
        (I, *profile(graph, edges, I, weights))
        for I in independent_sets(graph)
        if len(I) < len(graph)
    ]
    return whole, result


def margin(weights, result):
    total = sum(weights)
    return min(
        25 * added - p * (2 * total - p)
        for I, _, added in result
        for p in [sum(weights[v] for v in I)]
    )


def check_neighborhood(graph, edges):
    # Cut 63 has six monochromatic edges. Multiplication by 5 modulo 13
    # generates a neighborhood-transitive stabilizer after recentering at vertex 4.
    center = 4
    neighbors = graph[center]
    assert all(v in neighbors or graph[v] & neighbors for v in range(13))
    assert profile(graph, edges, sorted(neighbors), [1] * 13)[0] == 2
    degrees = Counter()
    for m in (1, 5, 8, 12):
        perm = [(center + (v - center) * m) % 13 for v in range(13)]
        assert sorted(perm) == list(range(13))
        assert all(perm[j] in graph[perm[i]] for i, j in edges)
        mask = sum(1 << perm[v] for v in range(13) if 63 >> v & 1)
        mono = [(i, j) for i, j in edges if ((mask >> i ^ mask >> j) & 1) == 0]
        assert (
            len(mono) == 6
            and sum(i not in neighbors and j not in neighbors for i, j in mono) == 2
        )
        for i, j in mono:
            degrees.update([i, j])
    assert all(degrees[v] == 4 for v in neighbors)


def main():
    pentagon = circulant(5, [1, 4])
    D, cases = all_profiles(pentagon, [1] * 5)
    assert D == 1 and len(cases) == 10 and margin([1] * 5, cases) == 9
    graph = circulant(13, [4, 6, 7, 9])
    edges = list(edges_of(graph))
    assert len(edges) == 26 and all(
        graph[i] & graph[j] or j in graph[i] for i, j in combinations(range(13), 2)
    )
    D, cases = all_profiles(graph, [1] * 13)
    observed = Counter((len(I), q, added) for I, q, added in cases)
    assert D == 6 and margin([1] * 13, cases) == 12
    assert observed == {
        (1, 4, 2): 13,
        (2, 3, 3): 52,
        (3, 2, 4): 78,
        (4, 1, 5): 26,
        (4, 2, 4): 13,
    }
    assert max(25 * q + len(I) * (26 - len(I)) for I, q, _ in cases) == 138
    weights = [100] * 12 + [101]
    _, weighted = all_profiles(graph, weights)
    min_gap = margin(weights, weighted)
    assert min_gap > 0
    check_neighborhood(graph, edges)
    print(
        "C5: all 10 independent deletions fail. C13: all 182 fail; minimum margin 12."
    )
    print(f"C13 unequal weights {weights}: minimum margin {min_gap}.")
    print(
        "C13 slack-aware repair: four optimum exterior cuts, mean border degree one at each neighbor."
    )


if __name__ == "__main__":
    main()
