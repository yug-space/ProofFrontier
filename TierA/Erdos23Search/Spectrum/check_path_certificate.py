"""Replay the rational five-vertex certificate of arXiv:2204.00093v4, Lemma 2.3."""

from fractions import Fraction
from itertools import combinations, permutations

VERTICES = tuple(range(5))
PAIRS = tuple(combinations(VERTICES, 2))
WEIGHTS = tuple(Fraction(a, b) for a, b in
                [(1, 33), (12, 209), (3, 1147), (231, 163), (17, 84), (12, 293)])


def neighbors(adj, vertex, other_vertices):
    return sum(adj[vertex][other] for other in other_vertices)


def edges(adj, vertices):
    return sum(adj[u][v] for u, v in combinations(vertices, 2))


def square_columns(adj):
    total = [0] * 6
    for roots in permutations(VERTICES, 3):
        left, right = (v for v in VERTICES if v not in roots)
        signature = edges(adj, roots)
        if signature == 0:
            score = (0, 13, -52, 84)
            total[0] += score[neighbors(adj, left, roots)] * score[neighbors(adj, right, roots)]
        elif signature == 1 and neighbors(adj, roots[0], roots) == 0:
            def score(vertex):
                vertices = (*roots, vertex)
                count = edges(adj, vertices)
                if count == 1:
                    return 0
                if count == 3:
                    return -63
                return 31 if any(neighbors(adj, v, vertices) == 0 for v in vertices) else 3
            total[1] += score(left) * score(right)

    for root in VERTICES:
        rest = tuple(v for v in VERTICES if v != root)

        def score(vertices):
            a, b = vertices
            degree = adj[root][a] + adj[root][b]
            if degree == 2:
                return 58
            if degree == 1:
                return -14 if adj[a][b] else -55
            return 94 if adj[a][b] else 0

        for selected in combinations(rest, 2):
            complement = tuple(v for v in rest if v not in selected)
            total[2] += score(selected) * score(complement)

    for u, v in permutations(VERTICES, 2):
        rest = [a for a in VERTICES if a not in (u, v)]
        for marker, left, right in permutations(rest):
            if adj[u][v]:
                if not adj[v][marker]:
                    continue
                index = lambda x: 0 if not (adj[u][x] or adj[v][x]) else 1 + adj[u][x]
                a, b = index(left), index(right)
                total[4] += (14, 19, -44)[a] * (14, 19, -44)[b]
                total[5] += (9, -14, -3)[a] * (9, -14, -3)[b]
            elif adj[v][marker] and not adj[u][marker]:
                score = (0, 2, 10, -24)
                total[3] += score[2 * adj[u][left] + adj[v][left]] * score[
                    2 * adj[u][right] + adj[v][right]]
    return tuple(Fraction(x, d) for x, d in zip(total, (60, 60, 30, 120, 120, 120)))


def verify():
    positive = zero = 0
    minimum = None
    for mask in range(1 << len(PAIRS)):
        adj = [[0] * len(VERTICES) for _ in VERTICES]
        for bit, (u, v) in enumerate(PAIRS):
            adj[u][v] = adj[v][u] = (mask >> bit) & 1
        if any(edges(adj, triple) == 3 for triple in combinations(VERTICES, 3)):
            continue
        paths3 = sum(edges(adj, triple) == 2 for triple in combinations(VERTICES, 3))
        paths4 = sum(edges(adj, four) == 3 and max(neighbors(adj, v, four) for v in four) == 2
                     for four in combinations(VERTICES, 4))
        columns = square_columns(adj)
        slack = 3 * paths3 - Fraction(47 * paths4, 5) - sum(
            a * b for a, b in zip(WEIGHTS, columns))
        assert slack >= 0, (mask, slack)
        if slack == 0:
            assert paths3 == paths4 == 0 and all(column == 0 for column in columns)
            zero += 1
        else:
            positive += 1
            minimum = slack if minimum is None else min(minimum, slack)

    assert positive + zero == 388
    print(f"{positive + zero} labelled triangle-free graphs. "
          f"{positive} positive margins, {zero} zero margins, minimum positive margin {minimum}.")


if __name__ == "__main__":
    verify()
