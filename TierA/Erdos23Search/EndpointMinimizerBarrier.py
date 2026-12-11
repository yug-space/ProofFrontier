"""Exhaustively replay endpoint-minimizer restrictions for independent-pair transfer."""

from fractions import Fraction
from itertools import combinations

from IndependentPairTransfer import cut_rows

CYCLE = tuple((i, (i + 1) % 5) for i in range(5))
TEMPLATE = (
    (0, 2), (1, 3), (1, 4), (2, 4), (0, 5), (3, 5), (4, 5), (0, 6), (1, 6),
    (2, 7), (3, 7), (4, 8), (6, 8), (7, 8), (2, 9), (3, 9), (6, 9),
    (5, 10), (6, 10), (7, 10),
)

EIGHT = (
    (0, 2), (1, 3), (2, 3), (0, 5), (1, 5), (0, 6), (1, 6), (4, 6),
    (3, 7), (4, 7), (5, 7),
)
NINE = EIGHT + ((2, 8), (4, 8), (5, 8))


def replay(weights, edges, pair, split, witness, expected, in_band, maximal):
    a, b = pair
    n = len(weights)
    edge_set = {tuple(sorted(e)) for e in edges}
    assert len(edge_set) == len(edges) and tuple(sorted(pair)) not in edge_set
    assert all(not {(i, j), (i, k), (j, k)} <= edge_set
               for i, j, k in combinations(range(n), 3))
    addable = {(i, j) for i, j in combinations(range(n), 2) if (i, j) not in edge_set
               and not any(tuple(sorted((i, v))) in edge_set and tuple(sorted((j, v))) in edge_set
                           for v in range(n))}
    assert maximal == (not addable)
    assert all(w > 0 for w in weights) and 0 < split < 1
    mass, total = weights[a] + weights[b], sum(weights)
    budget = Fraction(total ** 2, 25)
    endpoint = [list(weights), list(weights)]
    endpoint[0][a], endpoint[0][b] = mass, 0
    endpoint[1][a], endpoint[1][b] = 0, mass

    def costs(mask):
        return tuple(sum(w[i] * w[j] for i, j in edges if ((mask >> i) ^ (mask >> j)) & 1 == 0)
                     for w in endpoint)

    # Include every raw endpoint minimizer, even nonoptimal choices for the zero-mass vertex.
    raw = {costs(mask) for mask in range(1 << n)}
    efficient = {(r + mass * u, r + mass * v)
                 for r, u, v in cut_rows(weights, edges, a, b)}
    left, right = min(raw), min(raw, key=lambda p: p[::-1])
    assert (left, right) == (min(efficient), min(efficient, key=lambda p: p[::-1]))
    restricted = {p for p in raw if p[0] == left[0] or p[1] == right[1]}
    restricted_loss = min((1 - split) * x + split * y for x, y in restricted)
    actual_density = tuple(Fraction(2 * sum(w[i] * w[j] for i, j in edges), total ** 2)
                           for w in endpoint)
    split_density = (1 - split) * actual_density[0] + split * actual_density[1]
    assert (left, right, restricted_loss, costs(witness), actual_density) == expected
    assert max(costs(witness)) <= budget < restricted_loss
    if in_band:
        assert Fraction(2486, 10000) < split_density < Fraction(3197, 10000)
    print(f"n={n}, split={split}, density={split_density}, endpoint minimizers ≥{restricted_loss}, "
          f"budget={budget}, single-cut endpoint costs={costs(witness)}")


if __name__ == "__main__":
    replay((2, 1, 1, 1, 1), CYCLE, (0, 2), Fraction(1, 2), 5,
           ((0, 3), (3, 0), Fraction(3, 2), (1, 1), (Fraction(7, 18),) * 2), False, True)
    replay((2, 3, 2, 4, 11, 5, 12, 6, 4, 6, 2), TEMPLATE, (6, 4), Fraction(13, 25), 216,
           ((48, 209), (226, 42), Fraction(3258, 25), (60, 60),
            (Fraction(370, 1083), Fraction(108, 361))), True, True)
    replay((1, 1, 7, 8, 8, 4, 7, 3, 2, 4, 6), TEMPLATE, (6, 4), Fraction(18, 35), 752,
           ((52, 157), (160, 55), 106, (75, 75), (Fraction(92, 289),) * 2), True, True)
    replay((4, 5, 6, 4, 6, 3, 4, 4), EIGHT, (4, 2), Fraction(1, 2), 27,
           ((28, 76), (76, 28), 52, (32, 32), (Fraction(23, 72),) * 2), True, False)
    replay((6, 7, 10, 6, 10, 5, 6, 6, 1), NINE, (4, 2), Fraction(1, 2), 57,
           ((71, 191), (191, 71), 131, (72, 92), (Fraction(344, 1083),) * 2), True, True)
