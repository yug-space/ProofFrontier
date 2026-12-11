"""All five-root conditional single-vertex stability rows on one coloured cut."""

import json
from fractions import Fraction
from math import lcm

import numpy as np
from clebsch_marginal import WITNESS, histogram
from paired_six import adjacency, colored_states, cuts, first, slots
from scipy.sparse import coo_matrix


def matrix(graphs):
    i, j, k, l, u, v = slots
    roots = (i, j, k, l, u)
    rows, cols, data = [], [], []
    for pos, g in enumerate(graphs):
        adj = adjacency(6, g)
        a = np.array([[(adj[x] >> y) & 1 for y in range(6)] for x in range(6)])
        graph = sum(
            a[x, y] << (b * (b - 1) // 2 + h)
            for b, y in enumerate(roots)
            for h, x in enumerate(roots[:b])
        )
        for ci, c in enumerate(cuts):
            pattern = sum((c[x] ^ c[i]) << j for j, x in enumerate(roots[1:]))
            sig = 16 * graph + pattern
            gain = a[i, v] * (1 - 2 * (c[i] == c[v]))
            scores = np.bincount(sig, weights=gain, minlength=16384).astype(int)
            active = np.flatnonzero(scores)
            rows.extend(active)
            cols.extend([pos * len(cuts) + ci] * len(active))
            data.extend(scores[active])
    return coo_matrix(
        (data, (rows, cols)), shape=(16384, len(graphs) * len(cuts))
    ).tocsr()


def main():
    graphs = [g for red, g in colored_states() if red == 0]
    keep = np.flatnonzero(histogram(graphs))
    rows = matrix([graphs[i] for i in keep])
    entries = [
        (k, Fraction(w))
        for k, w in json.loads(
            WITNESS.with_name("clebsch_diagonal_witness.json").read_text()
        )
    ]
    den = lcm(*(w.denominator for _, w in entries))
    idx = [k // len(first) * len(cuts) + first[k % len(first)] for k, _ in entries]
    gains = rows[:, idx].toarray().astype(object) @ np.array(
        [int(w * den) for _, w in entries], dtype=object
    )
    index = int(np.argmin(gains))
    print(
        f"Five-root vertex stability: {sum(g < 0 for g in gains)} violated labelled rows; "
        f"least gain {Fraction(int(gains[index]), 720 * den)}, graph/colours {divmod(index, 16)}"
    )
    assert gains[index] < 0


if __name__ == "__main__":
    main()
