"""Exact four-root tests for independence of the two active cuts."""

import json
from fractions import Fraction
from itertools import permutations

import numpy as np
from clebsch_marginal import WITNESS, histogram
from paired_six import adjacency, colored_states, cuts, first, second


def matrices():
    graphs = [e for red, e in colored_states() if red == 0]
    keep = np.flatnonzero(histogram(graphs))
    records = json.loads(WITNESS.read_text())
    matrices = {}
    for column, w in records:
        g, pair = divmod(column, len(first))
        a = adjacency(6, graphs[keep[g]])
        c, d = cuts[first[pair]], cuts[second[pair]]
        weight = (
            Fraction(
                w,
            )
            / 720
        )
        for order in permutations(range(6), 4):
            mask = sum(
                ((a[v] >> u) & 1) << (j * (j - 1) // 2 + i)
                for j, v in enumerate(order)
                for i, u in enumerate(order[:j])
            )

            def pattern(bits, vertices):
                return sum(
                    int(bits[v] ^ bits[vertices[0]]) << j
                    for j, v in enumerate(vertices[1:])
                )

            i, j = pattern(c, order), pattern(d, order)
            block = matrices.setdefault(mask, np.zeros((8, 8), dtype=object))
            block[i, j] += weight
            block[j, i] += weight
    assert sum(m.sum() for m in matrices.values()) == 1
    return matrices


def main():
    worst = None
    for mask, m in matrices().items():
        _, vec = np.linalg.eigh(np.array(m, dtype=float))
        direction = np.rint(vec[:, 0] * 8).astype(int)
        score = direction @ m @ direction
        if worst is None or score < worst[0]:
            worst = (score, mask, direction.tolist())
    print("Exact four-root square:", worst)
    assert worst[0] < 0


if __name__ == "__main__":
    main()
