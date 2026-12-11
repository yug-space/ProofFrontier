"""Independent pentagon-switch check on the maximal 34-vertex dihedral example."""

from collections import Counter

ROOTS = (0, 1, 5, 10, 2)
TWINS = (3, 4, 14, 13, 8)
BASE = (*ROOTS, 15, 9, 7, 11, 6, 12)
GENERATORS = (1, 2, 4, 8, 15)
WITNESS = (
    0,
    10,
    1,
    1,
    13,
    13,
    1,
    2,
    14,
    14,
    2,
    2,
    5,
    0,
    10,
    12,
    0,
    1,
    8,
    14,
    4,
    2,
    2,
    14,
    3,
    15,
    5,
    0,
    0,
    10,
    12,
    0,
    13,
    1,
)


def penalty(x, y):
    if x == y:
        return 2
    return int((x ^ y) not in GENERATORS)


def dihedral():
    graph = [set() for _ in range(34)]
    for i in range(17):
        for j in (6, 7, -6, -7):
            graph[i].add((i + j) % 17)
            graph[i + 17].add(17 + (i + j) % 17)
        for j in (0, 3, 4, 5, 8):
            k = 17 + (i + j) % 17
            graph[i].add(k)
            graph[k].add(i)
    return graph


def pentagons(graph):
    for a, neighbors in enumerate(graph):
        for b in neighbors:
            if b <= a:
                continue
            for c in graph[b]:
                if c <= a:
                    continue
                for d in graph[c]:
                    if d <= a or d == b:
                        continue
                    for e in graph[d] & neighbors:
                        if e > b:
                            yield a, b, c, d, e


def best_switch(graph, edges, profiles):
    baseline = sum(penalty(BASE[profiles[u]], BASE[profiles[v]]) for u, v in edges)
    candidates = []
    for v, i in enumerate(profiles):
        if i < 5:
            gains = sum(
                penalty(BASE[i], BASE[profiles[w]])
                - penalty(TWINS[i], BASE[profiles[w]])
                for w in graph[v]
            )
            if gains > 0:
                candidates.append((v, gains))

    # A nonpositive individual gain cannot help, since selecting adjacent
    # double vertices pays another unit. Check every remaining subset.
    def best(index, selected):
        if index == len(candidates):
            return 0
        v, gain = candidates[index]
        keep = best(index + 1, selected)
        change = gain - len(graph[v] & selected) + best(index + 1, selected | {v})
        return max(keep, change)

    return len(edges) + 2 * (baseline - best(0, set()))


def main():
    graph = dihedral()
    assert all(len(n) == 9 for n in graph)
    edges = [(u, v) for u, n in enumerate(graph) for v in n if u < v]
    assert len(edges) == 153
    for u in range(34):
        for v in range(u):
            assert bool(graph[u] & graph[v]) == (v not in graph[u])
    signatures = [
        frozenset(i for i, r in enumerate(ROOTS) if not penalty(r, label))
        for label in BASE
    ]
    profile_ids = {s: i for i, s in enumerate(signatures)}
    assert len(profile_ids) == 11
    counts = Counter()
    for roots in pentagons(graph):
        profiles = [
            profile_ids[frozenset(i for i, r in enumerate(roots) if r in ns)]
            for ns in graph
        ]
        counts[best_switch(graph, edges, profiles)] += 1
    assert sum(counts.values()) == 3060 and min(counts) == 241
    relaxed_roots = (0, 6, 12, 1, 7)
    assert tuple(WITNESS[r] for r in relaxed_roots) == ROOTS
    assert all(
        penalty(WITNESS[v], ROOTS[i]) == 0
        for v, ns in enumerate(graph)
        for i, r in enumerate(relaxed_roots)
        if r in ns
    )
    histogram = Counter(penalty(WITNESS[u], WITNESS[v]) for u, v in edges)
    score = len(edges) + 2 * sum(p * count for p, count in histogram.items())
    assert score == 209 and 5 * score < len(graph) ** 2 < 5 * min(counts)
    cuts = [
        sum(
            ((WITNESS[u] & mask).bit_count() ^ (WITNESS[v] & mask).bit_count()) % 2 == 0
            for u, v in edges
        )
        for mask in (14, 13, 11, 7, 15)
    ]
    assert sum(cuts) == score
    print(f"{sum(counts.values())} pentagons. Best exact-profile score {min(counts)}.")
    print(
        f"Relaxed edge penalties {dict(sorted(histogram.items()))}. Character losses {cuts}, sum {score}."
    )


if __name__ == "__main__":
    main()
