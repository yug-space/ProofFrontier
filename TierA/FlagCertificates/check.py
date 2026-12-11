"""Verify the balanced-cut table and rational separating certificates for 25 vertices."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
import json

import numpy as np

from graph_tables import edge_tables, moment_tables


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def weight(d):
    return 2 if d >= 5 and d % 2 else 1


def sign(x):
    return (x > 0) - (x < 0)


def collision(d, e):
    total = choose(25, 12)
    correlation = 0
    for i, j in product(range(2), repeat=2):
        a, b = 2*i - 1, 2*j - 1
        for h, k in product(range(d), range(e)):
            ways = choose(d-1, h) * choose(e-1, k) * choose(25-d-e, 12-i-j-h-k)
            x = weight(d)*a - b - 2*h + d-1
            y = weight(e)*b - a - 2*k + e-1
            correlation += ways * sign(x) * sign(y)
    return Fraction(total + correlation, 2*total)


def raw_coefficients(edges, moments, q, kind, key, extra, m):
    if kind in ('cut', 'eq'):
        i, j, weights, freq = edges[key]
        if kind == 'eq':
            row = weights.sum(axis=0) - 60*m*freq
        else:
            assert len(extra) == max(max(i), max(j)) + 1
            assert all(type(x) is int and x in (-1, 0, 1) for x in extra)
            signs = np.array(extra)
            costs = q.denominator * (1 + signs[i]*signs[j])
            costs[(signs[i] == 0) & (signs[j] == 0)] = 2*q.numerator
            row = 120*q.denominator*26*freq - costs @ weights
    else:
        # Object integers avoid overflow during the quadratic form computation.
        block = moments[key].astype(object)
        if kind == 'psd':
            assert len(extra) == block.shape[1] and all(type(x) is int for x in extra)
            v = np.array(extra, dtype=object)
            row = -((v @ block) @ v)
        elif kind == 'int':
            j, a = extra
            assert type(j) is int and 0 <= j < block.shape[1] and type(a) is int
            r, s, _ = key
            full = choose(25-r, s)
            projections = block.sum(axis=2)
            row = (-full**2 * block[:, j, j] + (2*a+1)*full*projections[:, j]
                   - a*(a+1)*projections.sum(axis=1))
        else:
            raise ValueError(kind)
    return tuple(map(int, row))


def verify(directory):
    q = max(collision(d, e) for d in range(1, 25) for e in range(d, 26-d))
    assert q == Fraction(129097, 371450)
    assert q * 74 < 26
    print(f"Maximum monochromatic edge probability = {q}", flush=True)
    edges = edge_tables()
    moments = moment_tables()

    @cache
    def coefficient(kind, key, extra, m):
        row = raw_coefficients(edges, moments, q, kind, key, extra, m)
        norm = max(map(abs, row))
        return tuple(Fraction(x, norm) for x in row)

    paths = sorted(directory.glob('dual*.json'))
    expected = set(range(74, 87)) | set(range(105, 117))
    assert {int(path.stem[4:]) for path in paths} == expected
    for path in paths:
        cert = json.loads(path.read_text())
        m = cert['m']
        assert type(m) is int and m == int(path.stem[4:])
        total = [Fraction()] * 107
        for descriptor, multiplier in cert['terms']:
            kind, key, *rest = descriptor
            assert type(multiplier) is int and (kind == 'eq' or multiplier >= 0)
            extra = tuple(rest[0]) if kind in ('cut', 'psd') else tuple(rest)
            row = coefficient(kind, tuple(key), extra, m if kind == 'eq' else 0)
            assert len(row) == len(total)
            total = [x + multiplier*y for x, y in zip(total, row)]
        assert min(total) > 0, (m, min(total))
        print(f"{m} edges: all {len(total)} coefficients positive ({len(cert['terms'])} terms)", flush=True)


if __name__ == '__main__':
    verify(Path(__file__).resolve().parent)
