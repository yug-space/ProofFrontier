"""Verify D17 pentagon certificates and independently optimize the search's peak blow-up."""

import itertools
import json
from pathlib import Path

from challenger_check import dihedral
from challenger_pentagon import neighbours, pentagons

GRAPH = dihedral(17, 3264, 313)
EDGES = [(v, u) for u in range(34) for v in neighbours(GRAPH[u]) if v < u]
WEIGHTS = (
    112,
    0,
    237,
    0,
    156,
    695,
    321,
    0,
    849,
    204,
    0,
    0,
    541,
    0,
    1431,
    512,
    354,
    1353,
    0,
    72,
    0,
    0,
    735,
    954,
    0,
    73,
    0,
    0,
    156,
    527,
    123,
    136,
    0,
    459,
)


def verify_pentagons():
    cycles = {frozenset(c) for c in pentagons(GRAPH)}
    symmetries = []
    for shift, mult, swap in itertools.product(range(17), (1, 4, 13, 16), (0, 1)):
        perm = []
        for v in range(34):
            layer, index = divmod(v, 17)
            new_layer = layer ^ swap
            j = (shift + mult * (index - 4 * layer) + 4 * new_layer) % 17
            perm.append(17 * new_layer + j)
        assert set(perm) == set(range(34))
        assert all(GRAPH[perm[u]] >> perm[v] & 1 for u, v in EDGES)
        symmetries.append(perm)
    records = json.loads(
        Path(__file__).with_name("challenger_pentagon_weights.json").read_text()
    )
    count = 0
    for row in records:
        c = row["pentagon"]
        assert len(c) == len(set(c)) == len(row["cuts"]) == 5
        orbit = {frozenset(p[v] for v in c) for p in symmetries}
        assert len(orbit) == row["orbit_size"] and orbit <= cycles
        cycles -= orbit
        for k, mask in enumerate(row["cuts"]):
            end = {c[k], c[(k + 1) % 5]}
            mono = [(u, v) for u, v in EDGES if not ((mask >> u ^ mask >> v) & 1)]
            assert len(mono) <= 46
            assert [set(edge) for edge in mono if set(edge) <= set(c)] == [end]
            degrees = {u: sum(u in edge for edge in mono) for u in c}
            assert any(
                all(degrees[u] <= (x if u in end else y) for u in c)
                for x, y in ((3, 2), (5, 1))
            )
        count += len(orbit)
    assert not cycles and count == 3060
    return len(records), count


def exact_peak():
    support = {v for v, w in enumerate(WEIGHTS) if w}
    # Greedy maximal independent set. Its vertices can be colored independently
    # once a cut is fixed on its complement.
    available = set(support)
    independent = []
    while available:
        v = min(
            available,
            key=lambda u: (len(available.intersection(neighbours(GRAPH[u]))), u),
        )
        independent.append(v)
        available.remove(v)
        available.difference_update(neighbours(GRAPH[v]))
    fixed = sorted(support - set(independent))
    incident = [
        [(fixed.index(u), WEIGHTS[u] * WEIGHTS[v]) for u in fixed if GRAPH[u] >> v & 1]
        for v in independent
    ]
    totals = [sum(w for _, w in edges) for edges in incident]
    frozen = [
        (fixed.index(u), fixed.index(v), WEIGHTS[u] * WEIGHTS[v])
        for u, v in EDGES
        if u in fixed and v in fixed
    ]
    best = sum(totals) + sum(w for _, _, w in frozen)
    for mask in range(1 << (len(fixed) - 1)):
        loss = sum(w for i, j, w in frozen if not ((mask >> i ^ mask >> j) & 1))
        for total, edges in zip(totals, incident, strict=True):
            red = sum(w for i, w in edges if mask >> i & 1)
            loss += min(red, total - red)
        best = min(loss, best)
    mass = sum(WEIGHTS)
    e = sum(WEIGHTS[u] * WEIGHTS[v] for u, v in EDGES)
    assert (mass, e, best) == (10000, 15906018, 2883075)
    return mass, e, best, 1 << (len(fixed) - 1)


if __name__ == "__main__":
    print("pentagon representatives and covered pentagons", *verify_pentagons())
    print(
        "peak order, edges, minimum deletion and independent oracle assignments",
        *exact_peak(),
    )
