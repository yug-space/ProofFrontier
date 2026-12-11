"""Exact certificate for the neighborhood-supported cut obstruction on 4,200 vertices."""

from collections import Counter
from itertools import combinations


def dot(a, b):
    return (a & b).bit_count() % 2


def quotient():
    pairs = [(a, b) for a in range(7) for b in range(7) if not dot(a + 1, b + 1)]
    graph = [set() for _ in range(14 + 2 * len(pairs))]

    def edge(i, j):
        graph[i].add(j)
        graph[j].add(i)

    for a in range(7):
        for b in range(7):
            if dot(a + 1, b + 1):
                edge(a, 7 + b)
    for j, (a, b) in enumerate(pairs):
        for c in (14 + j, 35 + j):
            edge(a, c)
            edge(7 + b, c)
        for k, (x, y) in enumerate(pairs):
            if x != a and y != b:
                edge(14 + j, 35 + k)
    return graph


def main():
    graph = quotient()
    assert all(graph)
    edges = [(u, v) for u, v in combinations(range(56), 2) if v in graph[u]]
    assert all(
        bool(graph[u] & graph[v]) == (v not in graph[u])
        for u, v in combinations(range(56), 2)
    )
    core = [(a, b) for a, b in edges if b < 14]
    assert len(core) == 28
    strong = [
        s
        for s in range(1 << 14)
        if sum(((s >> u) ^ (s >> v)) & 1 == 0 for u, v in core) < 8
    ]
    assert len(strong) == 86
    assert all(max((s & 127).bit_count(), (s >> 7).bit_count()) >= 6 for s in strong)
    hist = Counter()
    least = {}
    for u, v in edges:
        kind = int(u >= 14) + int(v >= 14)
        hist[kind] += 1
        U = sum(1 << j for j in (graph[u] | graph[v]) if j < 14)
        assert max((U & 127).bit_count(), (U >> 7).bit_count()) <= 5
        sub = U
        while True:
            value = sum(((sub >> i) ^ (sub >> j)) & 1 == 0 for i, j in core)
            least[kind] = min(least.get(kind, 28), value)
            if not sub:
                break
            sub = (sub - 1) & U
    assert hist == {0: 28, 1: 84, 2: 336} and least == {0: 10, 1: 8, 2: 14}
    t = 297
    N = 14 * t + 42
    m = 28 * t * t + 84 * t + 336
    target = N * N // 25
    local = 8 * t * t
    natural = 42 * t
    assert N % 5 == 0 and 1243 * N * N < 10000 * m and 20000 * m < 3197 * N * N
    assert natural <= target < local
    print(
        f"base edge counts {dict(hist)}; minimum core losses {least}; strong supports {len(strong)}"
    )
    print(
        f"N={N}, m={m}, local minimum at least {local}, target {target}, explicit cut {natural}"
    )


if __name__ == "__main__":
    main()
