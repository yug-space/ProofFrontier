"""Certify homomorphic-target exclusions by averaging translated dihedral cuts."""

import argparse
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def rotate(word, shift, r):
    shift %= r
    return ((word << shift) | (word >> (r - shift))) & ((1 << r) - 1)


def generators(r, a, b):
    return (
        [i for i in range(1, r // 2 + 1) if a >> i & 1],
        [j for j in range(r) if b >> j & 1],
    )


def orbit_costs(r, rotations, reflections, side):
    # Two layers numbered i, r+i. For a reflection each orientation gives
    # the same count. The rotation generator and its inverse also agree.
    full = (1 << r) - 1
    l, h = side & full, side >> r
    assert not h >> r
    rot = [
        2 * r - (l ^ rotate(l, i, r)).bit_count() - (h ^ rotate(h, i, r)).bit_count()
        for i in rotations
    ]
    ref = [2 * (r - (rotate(l, j, r) ^ h).bit_count()) for j in reflections]
    return tuple(rot + ref)


def candidates(r, rot, ref, witness):
    full = (1 << r) - 1
    cuts = {}

    def add(side):
        row = orbit_costs(r, rot, ref, side)
        cuts.setdefault(row, side)

    add(witness)
    add(full)
    for k in range(1, r // 2 + 1):
        word = sum(1 << i for i in range(r) if (k * i) % r < (r + 1) // 2)
        for s in range(r):
            hi = rotate(word, s, r)
            add(word | (hi << r))
            add(word | ((hi ^ full) << r))
    return cuts


def verify(r, rot, ref, certificate):
    weights = [w for w, _ in certificate]
    assert all(w >= 0 for w in weights) and sum(weights) == 1
    rows = [orbit_costs(r, rot, ref, c) for _, c in certificate]
    return max(
        sum(w * row[j] for w, row in zip(weights, rows)) / (2 * r)
        for j in range(len(rot) + len(ref))
    )


def price_cuts(r, rot, ref, dual, rng, previous):
    """Seek a cut that lowers the LP's currently worst weighted orbit cost."""
    n = 2 * r
    adj = np.zeros((n, n))
    for j, step in enumerate(rot):
        for v in range(n):
            u = (v // r) * r + (v % r + step) % r
            adj[v, u] += dual[j] / 2
            adj[u, v] += dual[j] / 2
    for j, step in enumerate(ref):
        for v in range(r):
            u = r + (v + step) % r
            adj[v, u] += dual[len(rot) + j]
            adj[u, v] += dual[len(rot) + j]
    signs = rng.choice([-1, 1], size=(32, n)).astype(float)
    for i, c in enumerate(previous[:8]):
        signs[i] = [1 - 2 * (c >> v & 1) for v in range(n)]
    indices = np.arange(len(signs))
    field = signs @ adj
    for _ in range(4 * n):
        delta = signs * field
        chosen = delta.argmax(axis=1)
        active = delta[indices, chosen] > 1e-9
        if not active.any():
            break
        batch = indices[active]
        v = chosen[active]
        signs[batch, v] *= -1
        field[batch] += 2 * signs[batch, v, None] * adj[v]
    return [sum((1 << v) for v in range(n) if s[v] < 0) for s in signs]


def find_certificate(r, a, b, witness):
    rot, ref = generators(r, a, b)
    cuts = candidates(r, rot, ref, witness)
    rng = np.random.default_rng([r, a, b])
    for iteration in range(25):
        rows = np.array(list(cuts))
        distinct = list(cuts.values())
        num = len(rows)
        result = linprog(
            np.r_[np.zeros(num), 1.0],
            A_ub=np.c_[rows.T, -2 * r * np.ones(rows.shape[1])],
            b_ub=np.zeros(rows.shape[1]),
            A_eq=[np.r_[np.ones(num), 0.0]],
            b_eq=[1],
            bounds=(0, None),
            method="highs",
        )
        if not result.success:
            raise RuntimeError(result.message)
        selected = np.flatnonzero(result.x[:-1] > 1e-10)
        weights = [
            Fraction(float(result.x[i])).limit_denominator(10**8) for i in selected
        ]
        total = sum(weights)
        cert = [(w / total, distinct[i]) for w, i in zip(weights, selected)]
        bound = verify(r, rot, ref, cert)
        if bound <= Fraction(1, 4) or iteration == 24:
            return bound, cert
        dual = -result.ineqlin.marginals
        old = len(cuts)
        for side in price_cuts(r, rot, ref, dual, rng, [c for w, c in cert]):
            row = orbit_costs(r, rot, ref, side)
            if np.dot(dual, row) < result.fun - 1e-8:
                cuts.setdefault(row, side)
        if len(cuts) == old:
            return bound, cert
    raise RuntimeError("unreachable")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "listing",
        type=Path,
        help="complete --list-maximal output of challenger_dihedral",
    )
    args = parser.parse_args()
    passed = 0
    total = 0
    worst = (Fraction(-1), None)
    failures = []
    for line in args.listing.read_text().splitlines():
        if not line.startswith("graph "):
            continue
        r, a, b, _, c = map(int, line.split()[1:])
        loss, _cert = find_certificate(r, a, b, c)
        total += 1
        passed += loss <= Fraction(1, 4)
        if loss > Fraction(1, 4):
            failures.append((r, a, b, str(loss)))
        if loss > worst[0]:
            worst = loss, (r, a, b)
    print(
        f"{passed}/{total} maximal representatives have an exactly checked cover at 1/4"
    )
    print(f"Worst achieved cover {worst}; above threshold {len(failures)}")
    print("First above threshold:", failures[:8])


if __name__ == "__main__":
    main()
