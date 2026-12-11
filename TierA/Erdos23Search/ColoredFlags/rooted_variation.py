"""Separate four-root cut inequalities to bound distance from the Clebsch sample law."""

from fractions import Fraction
from itertools import combinations, permutations

import numpy as np
from clebsch_marginal import histogram
from paired_six import adjacency, colored_states, slots

PAIRS = tuple(combinations(range(4), 2))
TARGET_NUM, TARGET_DEN = 2, 25


def root_types():
    seen = set()
    for code in range(64):
        edges = {pair for i, pair in enumerate(PAIRS) if code >> i & 1}
        if any(
            all(e in edges for e in combinations(triple, 2))
            for triple in combinations(range(4), 3)
        ):
            continue
        seen.add(
            min(
                sum(
                    int(tuple(sorted((p[x], p[y]))) in edges) << i
                    for i, (x, y) in enumerate(PAIRS)
                )
                for p in permutations(range(4))
            )
        )
    return sorted(seen)


def policy_rows(graphs, code):
    cells = [
        x
        for x in range(16)
        if all(
            not (code >> k & 1 and x >> a & 1 and x >> b & 1)
            for k, (a, b) in enumerate(PAIRS)
        )
    ]
    pairs = list(combinations(cells, 2))
    cuts = np.arange(1 << (len(cells) - 1))
    colors = (cuts[:, None] >> np.arange(len(cells))) & 1
    join = np.stack(
        [colors[:, cells.index(a)] ^ colors[:, cells.index(b)] for a, b in pairs],
        axis=1,
    )
    cross = []
    baseline = []
    for graph in graphs:
        ad = adjacency(6, graph)
        a = np.array([[(line >> j) & 1 for j in range(6)] for line in ad])
        r0, r1, r2, r3, u, v = slots
        root = (r0, r1, r2, r3)
        t = sum(a[root[x], root[y]] << k for k, (x, y) in enumerate(PAIRS))
        p = sum(a[root[i], u] << i for i in range(4))
        q = sum(a[root[i], v] << i for i in range(4))
        valid = t == code
        active = valid & (a[u, v] == 1)
        h = np.bincount(
            16 * np.minimum(p[active], q[active]) + np.maximum(p[active], q[active]),
            minlength=256,
        )
        cross.append([h[x * 16 + y] for x, y in pairs])
        baseline.append(TARGET_DEN * int(active.sum()) - TARGET_NUM * int(valid.sum()))
    return np.array(baseline) - TARGET_DEN * (join @ np.array(cross).T)


def main():
    graphs = [e for red, e in colored_states() if red == 0]
    counts = histogram(graphs).astype(np.int64)
    rows = {c: policy_rows(graphs, c) for c in root_types()}
    # In the labelled representative of 2K2 with code 12 this is the
    # complement of the cut selecting vertices that see both root edges.
    row = rows[12][87]
    assert (int(row.min()), int(row.max())) == (-128, 1472)
    assert Fraction(int(row @ counts), 16**6 * 720 * 25) == -Fraction(21, 163840)
    donor = graphs.index(1108)
    receiver = graphs.index(1456)
    assert row[donor] == row.min() and row[receiver] == row.max()
    radius = Fraction(-int(row @ counts), 16**6 * int(row.max() - row.min()))
    assert radius == Fraction(189, 131072)
    adjusted = counts.copy()
    transferred = radius * 16**6
    assert transferred.denominator == 1
    adjusted[donor] -= int(transferred)
    adjusted[receiver] += int(transferred)
    assert adjusted.min() >= 0 and adjusted.sum() == 16**6
    for matrix in rows.values():
        # |coefficient| ≤ 25*720 and total mass is 16**6.
        assert 25 * 720 * 16**6 < 2**63
        assert int((matrix @ adjusted).min()) >= 0
    # The boundary of the relaxed simplex already violates a graph moment.
    # Over three iid vertices, E[(degree/N-5/16)^2] = E[wedge] - (5/8)E[edge] + 25/256.
    variance = []
    for graph in graphs:
        degrees = [x.bit_count() for x in adjacency(6, graph)]
        edge = Fraction(sum(degrees), 30)
        wedge = Fraction(sum(d * (d - 1) for d in degrees), 120)
        variance.append(wedge - Fraction(5, 8) * edge + Fraction(25, 256))

    def expected(hist):
        return sum(int(w) * v for w, v in zip(hist, variance)) / 16**6

    assert expected(counts) == 0 and expected(adjusted) == -radius / 120
    print(
        f"{sum(len(R) for R in rows.values())} deterministic policy rows pass. "
        f"Exact distance from the reference to their feasible simplex: {radius}."
    )
    print(f"Move {int(transferred)} counts out of 16**6 from mask 1108 to mask 1456.")


if __name__ == "__main__":
    main()
