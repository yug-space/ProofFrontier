"""Replay both sides of the optimal fractional cut cover on the second Mycielskian of C5."""

from collections import Counter
from itertools import product

from FractionalPrismBarrier import mycielski


# Each seed stands for its ten rotations and reflections, counting multiplicities.
SEEDS = [
    (4188325, 12), (2227213, 5), (2096096, 3), (1555188, 4),
    (1549044, 5), (2190381, 3), (4147689, 3), (4058277, 1),
    (3111401, 1), (4062213, 5), (2976813, 6),
]

# Edge weights witnessing optimality of the uniform per-edge guarantee.
ORBIT_WEIGHTS = {
    (0, 1): 6, (0, 6): 4, (0, 12): 4, (0, 17): 2, (5, 10): 6,
    (5, 12): 3, (5, 21): 0, (10, 16): 2, (11, 22): 6,
    (16, 22): 2, (21, 22): 0,
}


def symmetries():
    for sign, offset in product((1, -1), range(5)):
        perm = [(sign * i + offset) % 5 for i in range(5)]
        for _ in range(2):
            order = len(perm)
            perm += [i + order for i in perm] + [2 * order]
        yield perm


def minimum_cut_loss(weights):
    # Complementation fixes the apex at zero. The eleven shadows are independent,
    # so each chooses its optimal side once the eleven original vertices are set.
    inside = []
    shadow_neighbors = [[] for _ in range(11)]
    for (i, j), weight in weights.items():
        if j < 11:
            inside.append((i, j, weight))
        elif j == 22:
            assert 11 <= i < 22
            shadow_neighbors[i - 11].append((22, weight))
        else:
            assert i < 11 <= j < 22
            shadow_neighbors[j - 11].append((i, weight))
    best = sum(weights.values())
    for mask in range(1 << 11):
        loss = sum(w for i, j, w in inside if ((mask >> i) ^ (mask >> j)) & 1 == 0)
        for neighbors in shadow_neighbors:
            totals = [0, 0]
            for v, w in neighbors:
                totals[(mask >> v) & 1] += w
            loss += min(totals)
        best = min(best, loss)
    return best


def check():
    n, edges = 5, [(i, (i + 1) % 5) for i in range(5)]
    for _ in range(2):
        n, edges = mycielski(n, edges)
    edges = {tuple(sorted(pair)) for pair in edges}
    assert (n, len(edges)) == (23, 71)
    cuts = Counter()
    perms = list(symmetries())
    for perm in perms:
        for mask, multiplicity in SEEDS:
            image = sum(((mask >> i) & 1) << j for i, j in enumerate(perm))
            cuts[image] += multiplicity
    losses = [sum(k for m, k in cuts.items() if ((m >> i) ^ (m >> j)) & 1 == 0)
              for i, j in edges]
    assert (sum(cuts.values()), max(losses)) == (480, 120)
    orbits = {e: min(tuple(sorted((p[e[0]], p[e[1]]))) for p in perms) for e in edges}
    assert set(orbits.values()) == ORBIT_WEIGHTS.keys()
    weights = {e: ORBIT_WEIGHTS[rep] for e, rep in orbits.items()}
    total, optimum = sum(weights.values()), minimum_cut_loss(weights)
    assert (total, optimum) == (240, 60)
    print(f"{len(cuts)} distinct cuts, 480 with multiplicity, maximum edge loss 120")
    print(f"Dual minimum monochromatic weight {optimum} of {total} over all cuts")


if __name__ == "__main__":
    check()
