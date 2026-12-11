"""Check all deterministic four-root adjacency-profile cut averages on a 40-vertex graph."""

from fractions import Fraction
from itertools import combinations

import numpy as np
from challenger_check import dihedral, is_triangle_free, maximal


def profile_counts(adjacency):
    """Count unordered edges by root type and endpoint profiles, fixing root zero by translation."""
    n = len(adjacency)
    u, v = np.triu(adjacency, 1).nonzero()
    counts = np.zeros((64, 256), dtype=np.int64)
    frequency = np.zeros(64, dtype=np.int64)
    y, z = np.indices((n, n)).reshape(2, -1)
    for x in range(n):
        roots = (np.zeros_like(y), np.full_like(y, x), y, z)
        types = sum(
            adjacency[a, b] << i for i, (a, b) in enumerate(combinations(roots, 2))
        )
        profiles = sum(adjacency[root] << i for i, root in enumerate(roots))
        low = np.minimum(profiles[:, u], profiles[:, v])
        high = np.maximum(profiles[:, u], profiles[:, v])
        indices = 256 * types[:, None] + 16 * low + high
        frequency += np.bincount(types, minlength=64)
        counts += np.bincount(indices.ravel(), minlength=64 * 256).reshape(64, 256)
    assert frequency.sum() == n**3
    assert np.array_equal(counts.sum(axis=1), frequency * len(u))
    return frequency, counts


def minimum_loss(row):
    """Enumerate both colours on all observed profiles up to cut complementation."""
    pair_counts = row.reshape(16, 16)
    profiles = np.flatnonzero(pair_counts.sum(axis=0) + pair_counts.sum(axis=1))
    masks = np.arange(1 << (len(profiles) - 1))
    colors = (masks[:, None] >> np.arange(len(profiles))) & 1
    losses = np.full(len(masks), row.sum())
    for i, j in combinations(range(len(profiles)), 2):
        losses -= pair_counts[profiles[i], profiles[j]] * (colors[:, i] ^ colors[:, j])
    return int(losses.min())


def main():
    graph = dihedral(20, 84560, 15)
    n = len(graph)
    assert is_triangle_free(graph) and maximal(graph)
    adjacency = np.array([[(g >> v) & 1 for v in range(n)] for g in graph])
    frequency, counts = profile_counts(adjacency)
    optimum = min(
        Fraction(2 * minimum_loss(row), n**2 * int(freq))
        for freq, row in zip(frequency, counts)
        if freq
    )
    unrestricted = 1097365193727
    loss = (
        sum(
            (g & (unrestricted if unrestricted >> v & 1 else ~unrestricted)).bit_count()
            for v, g in enumerate(graph)
        )
        // 2
    )
    assert optimum == Fraction(18583, 212000) > Fraction(2, 25)
    assert loss == 52 and 25 * loss < n**2
    print(f"Best four-root conditional ordered average {optimum}.")
    print(
        f"Explicit unrestricted cut loses {loss} edges against a budget of {n**2 // 25}."
    )


if __name__ == "__main__":
    main()
