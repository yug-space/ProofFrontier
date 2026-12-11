"""Replay rational D17 cuts for five arbitrarily weighted vertices inducing a pentagon."""

import argparse
import gzip
import itertools
import json
from fractions import Fraction
from functools import cache
from math import lcm
from pathlib import Path

from counter_exception_faces import (
    GRAPH,
    N,
    bits,
    candidates,
    colorings,
    cut_stats,
    faces,
    symmetries,
)

DATA = Path(__file__).with_name("counter_pentagon_faces.json.gz")


def solve_active(rows):
    """Solve five independent equalities, or return None when singular."""
    matrix = [[Fraction(n) for n in row] for row in rows]
    for col in range(5):
        pivot = next((i for i in range(col, 5) if matrix[i][col]), None)
        if pivot is None:
            return None
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        matrix[col] = [n / matrix[col][col] for n in matrix[col]]
        for i in range(5):
            if i != col:
                matrix[i] = [
                    n - matrix[i][col] * m for n, m in zip(matrix[i], matrix[col])
                ]
    return tuple(row[-1] for row in matrix)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


@cache
def extreme_weights():
    """Vertices of sum y_i=1, y_i>=0, y_i+y_(i+1)>=y_0+y_1."""
    edges = [[int(i in (j, (j + 1) % 5)) for i in range(5)] for j in range(5)]
    positive = [[int(i == j) for i in range(5)] for j in range(5)]
    inequalities = positive + [[x - y for x, y in zip(e, edges[0])] for e in edges[1:]]
    vertices = set()
    for active in itertools.combinations(inequalities, 4):
        rows = [[1] * 6] + [[*row, 0] for row in active]
        vertex = solve_active(rows)
        if vertex is not None and all(dot(row, vertex) >= 0 for row in inequalities):
            vertices.add(vertex)
    assert len(vertices) == 8
    return sorted(vertices)


def pentagons(perms):
    for face, count in faces(5, perms):
        if next(colorings(face), None) is not None:
            continue
        cycle = [face[0]]
        for _ in range(4):
            cycle.append(
                next(v for v in face if v not in cycle and GRAPH[cycle[-1]] >> v & 1)
            )
        for i, j in itertools.combinations(range(5), 2):
            assert bool(GRAPH[cycle[i]] >> cycle[j] & 1) == (j - i in (1, 4))
        yield cycle, count


def verify_mark(cycle, recipe):
    mass = sum(w for _, w in recipe)
    assert mass > 0 and all(
        isinstance(w, int) and w > 0 and 0 <= c < 1 << N for c, w in recipe
    )
    q = 0
    border = [0] * 5
    for c, w in recipe:
        cost, deg, inner = cut_stats(cycle, c)
        assert len(inner) == 1 and set(inner[0]) == set(cycle[:2])
        q += w * cost
        border = [x + w * y for x, y in zip(border, deg)]
    return 25 * q <= 29**2 * mass and all(
        25 * dot(border, y) <= 58 * mass for y in extreme_weights()
    )


def discover(cycle, pools):
    import numpy as np
    from scipy.optimize import linprog

    side = bits((cycle[2], cycle[4]))
    points = {}
    thresholds = np.array([29**2 / 25] + [58 / 25] * len(extreme_weights()))
    for pool in pools:
        points.update(candidates(cycle, (side, bits(cycle) ^ side), pool))
        keys = sorted(points)
        mat = np.array(keys).T
        constraints = np.vstack(
            (mat[0], np.asarray(extreme_weights(), dtype=float) @ mat[1:])
        )
        for margin in (1e-6, 0):
            fit = linprog(
                np.zeros(len(keys)),
                A_ub=constraints,
                b_ub=thresholds - margin,
                A_eq=[np.ones(len(keys))],
                b_eq=[1],
                bounds=(0, None),
            )
            if not fit.success:
                continue
            rational = [
                (points[key], Fraction(float(p)).limit_denominator(10000000))
                for key, p in zip(keys, fit.x)
                if p > 1e-9
            ]
            mass = lcm(*(p.denominator for _, p in rational))
            recipe = sorted((cut, int(p * mass)) for cut, p in rational if p > 0)
            if verify_mark(cycle, recipe):
                return recipe
    raise RuntimeError(f"No certificate for marked pentagon {cycle}")


def generate(perms):
    seed = 16108093951
    base = {bits(p[i] for i in range(N) if seed >> i & 1) for p in perms}
    extra = {c ^ (1 << i) for c in base for i in range(N)}
    records = {}
    for cycle, _ in pentagons(perms):
        records[str(bits(cycle))] = [
            discover(cycle[i:] + cycle[:i], (base, extra)) for i in range(5)
        ]
    DATA.write_bytes(
        gzip.compress(json.dumps(records, separators=(",", ":")).encode(), mtime=0)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    perms = symmetries()
    if args.generate:
        generate(perms)
    records = json.loads(gzip.decompress(DATA.read_bytes()))
    orbits = covered = 0
    for cycle, count in pentagons(perms):
        recipes = records.pop(str(bits(cycle)))
        assert len(recipes) == 5
        for i, recipe in enumerate(recipes):
            assert verify_mark(cycle[i:] + cycle[:i], recipe)
        orbits += 1
        covered += count
    assert not records and (orbits, covered) == (25, 3060)
    print(
        f"Verified all {5 * orbits} marked-edge mixtures on {orbits} orbits covering {covered} pentagons."
    )


if __name__ == "__main__":
    main()
