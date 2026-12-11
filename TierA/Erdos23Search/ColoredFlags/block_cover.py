"""Two disjoint induced bipartite blocks on four roots and two endpoints."""

from functools import cache
from itertools import combinations

import numpy as np


@cache
def types():
    pairs = list(combinations(range(4), 2))

    def allowed(mask):
        edges = {p for j, p in enumerate(pairs) if mask & (1 << j)}
        return all(
            any(edge not in edges for edge in combinations(triple, 2))
            for triple in combinations(range(4), 3)
        )

    return [s for s in range(64) if allowed(s)]


def rows(a, cuts, slots):
    i, j, k, l, u, v = slots
    roots = (i, j, k, l)
    ty = sum(
        a[roots[x], roots[y]] << b for b, (x, y) in enumerate(combinations(range(4), 2))
    )
    edge = a[u, v]
    active = edge * (cuts[:, u] == cuts[:, v])
    output = []
    for mode in range(4):
        left, right = [], []
        for x in (u, v):
            ab = (a[i, x] | a[j, x]).astype(bool)
            cd = (a[k, x] | a[l, x]).astype(bool)
            select = (
                np.full_like(cuts[:, x], mode == 0, dtype=bool)
                if mode < 2
                else (cuts[:, x] == cuts[:, i]) == (mode == 2)
            )
            left.append(ab & (~cd | select))
            right.append(cd & (~ab | ~select))
        residual = edge * (~((left[0] & left[1]) | (right[0] & right[1]))) - 2 * active
        counts = np.array(
            [np.bincount(ty, weights=row, minlength=64) for row in residual], dtype=int
        )
        output.extend(counts[:, t] for t in types())
    return np.array(output)


def main():
    import json
    from fractions import Fraction

    from clebsch_marginal import WITNESS, histogram
    from paired_six import adjacency, colored_states, cuts, first, slots

    graphs = [g for r, g in colored_states() if r == 0]
    keep = np.flatnonzero(histogram(graphs))
    data = []
    for idx in keep:
        adj = adjacency(6, graphs[idx])
        a = np.array([[(adj[x] >> y) & 1 for y in range(6)] for x in range(6)])
        data.append(rows(a, cuts, slots))
    values = sum(
        Fraction(w) * m[:, c].astype(object)
        for k, w in json.loads(
            WITNESS.with_name("clebsch_diagonal_witness.json").read_text()
        )
        for g, pair in [divmod(k, len(first))]
        for m, c in [(data[g], first[pair])]
    )
    index = int(np.argmin(values))
    print(
        f"Tested {len(values)} block-cover inequalities. Least exact ordered slack "
        f"{values[index] / 720}, policy {index // len(types())}, root type {types()[index % len(types())]}"
    )


if __name__ == "__main__":
    main()
