"""Certify arbitrary exceptional weights with a uniform background on the D17 template."""

import argparse
import gzip
import itertools
import json
from fractions import Fraction
from math import comb, lcm
from pathlib import Path

from challenger_check import dihedral

GRAPH = dihedral(17, 3264, 313)
N = len(GRAPH)
EDGES = [(i, j) for i in range(N) for j in range(i) if GRAPH[i] >> j & 1]
DATA = Path(__file__).with_name("counter_exception_faces.json.gz")


def symmetries():
    result = []
    for shift, multiplier, swap in itertools.product(range(17), (1, 4, 13, 16), (0, 1)):
        perm = []
        for i in range(N):
            layer, x = divmod(i, 17)
            other = layer ^ swap
            y = (shift + multiplier * (x - 4 * layer) + 4 * other) % 17
            perm.append(17 * other + y)
        assert sorted(perm) == list(range(N))
        assert all(GRAPH[perm[u]] >> perm[v] & 1 for u, v in EDGES)
        result.append(perm)
    return result


def bits(vertices):
    return sum(1 << i for i in vertices)


def faces(size, perms):
    seen = set()
    for tail in itertools.combinations(range(1, N), size - 1):
        face = (0, *tail)
        if bits(face) in seen:
            continue
        orbit = {bits(p[i] for i in face) for p in perms}
        assert orbit.isdisjoint(seen)
        seen.update(orbit)
        yield face, len(orbit)
    assert len(seen) == comb(N, size)


def cut_stats(face, cut):
    remaining = ((1 << N) - 1) ^ bits(face)
    mono = [(u, v) for u, v in EDGES if ((cut >> u ^ cut >> v) & 1) == 0]
    outside = sum((remaining >> u) & (remaining >> v) & 1 for u, v in mono)
    border = [
        sum(
            (u == i and remaining >> v & 1) or (v == i and remaining >> u & 1)
            for u, v in mono
        )
        for i in face
    ]
    internal = [(u, v) for u, v in mono if u in face and v in face]
    return outside, border, internal


def works(q, p, k):
    # Check (k+Y)^2 >= 25*(q+pY) for every Y >= 0, including its vertex.
    if 25 * p <= 2 * k:
        return k * k >= 25 * q
    return 4 * k * p >= 25 * p * p + 4 * q


def expected(face, recipe):
    mass = sum(w for _, w in recipe)
    assert mass and all(
        isinstance(w, int) and 0 <= c < 1 << N and w > 0 for c, w in recipe
    )
    q = 0
    borders = [0] * len(face)
    for c, w in recipe:
        qi, pi, inner = cut_stats(face, c)
        assert not inner
        q += qi * w
        for i, val in enumerate(pi):
            borders[i] += w * val
    return Fraction(q, mass), Fraction(max(borders), mass)


def colorings(face):
    for pattern in range(1 << len(face)):
        c = bits(v for i, v in enumerate(face) if pattern >> i & 1)
        if all(
            (c >> i ^ c >> j) & 1
            for i, j in itertools.combinations(face, 2)
            if GRAPH[i] >> j & 1
        ):
            yield c


def candidates(face, patterns, base):
    mask = bits(face)
    remaining = ((1 << N) - 1) ^ mask
    outside_graph = [a & remaining for a in GRAPH]
    outside_edges = [
        (u, v) for u, v in EDGES if remaining >> u & 1 and remaining >> v & 1
    ]
    for outside in sorted({c & remaining for c in base}):
        q = sum(not ((outside >> u ^ outside >> v) & 1) for u, v in outside_edges)
        if q > (N - len(face)) ** 2 // 25 + 12:
            continue
        positive = [(outside_graph[i] & outside).bit_count() for i in face]
        negative = [outside_graph[i].bit_count() - a for i, a in zip(face, positive)]
        for pattern in patterns:
            cost = tuple(
                positive[j] if pattern >> i & 1 else negative[j]
                for j, i in enumerate(face)
            )
            yield (q, *cost), outside | pattern


def find_recipe(face, patterns, pools):
    import numpy as np
    from scipy.optimize import linprog

    k = N - len(face)
    points = {}
    for pool in pools:
        for key, cut in candidates(face, patterns, pool):
            if works(key[0], max(key[1:]), k):
                return [(cut, 1)]
            points[key] = cut
        points_list = sorted(points)
        mat = np.array(points_list, dtype=float).T
        for p in (2.5, 2.75, 2.25, 3, 2, 3.25, 3.5, 1.75, 3.75, 1.5, 4):
            ans = linprog(
                mat[0],
                A_ub=mat[1:],
                b_ub=[p] * len(face),
                A_eq=[np.ones(mat.shape[1])],
                b_eq=[1],
                bounds=(0, None),
            )
            if not ans.success or not works(ans.fun - 1e-8, p, k):
                continue
            prob = {
                points[key]: Fraction(float(x)).limit_denominator(100000)
                for key, x in zip(points_list, ans.x)
                if x > 1e-9
            }
            scale = lcm(*(x.denominator for x in prob.values()))
            recipe = sorted((c, int(v * scale)) for c, v in prob.items())
            q_exact, p_exact = expected(face, recipe)
            if works(q_exact, p_exact, k):
                return recipe
    return None


def generate(size, perms):
    m = 16108093951
    base = {bits(p[i] for i in range(N) if m >> i & 1) for p in perms}
    extra = {c ^ (1 << i) for c in base for i in range(N)}
    records, failed, pentagons = [], [], 0
    for face, orbit_size in faces(size, perms):
        patterns = list(colorings(face))
        if not patterns:
            pentagons += orbit_size
            continue
        cert = find_recipe(face, patterns, (base, extra))
        if cert is None:
            failed.append([bits(face), orbit_size])
        else:
            records.append([bits(face), cert])
    print(
        f"{size} exceptional vertices: {len(records)} certified orbits, {len(failed)} failed orbits, {pentagons} nonbipartite sets",
        flush=True,
    )
    return {"records": records, "failed": failed}


def verify(size, data, perms):
    records = dict(data["records"])
    failed = dict(data["failed"])
    assert len(records) == len(data["records"]) and not records.keys() & failed.keys()
    covered = unresolved = nonbipartite = mixed = 0
    for face, count in faces(size, perms):
        key = bits(face)
        if key in records:
            recipe = records.pop(key)
            q, p = expected(face, recipe)
            assert works(q, p, N - size)
            covered += count
            mixed += len(recipe) > 1
        elif key in failed:
            assert failed.pop(key) == count
            unresolved += count
        else:
            assert not list(colorings(face))
            nonbipartite += count
    assert not records and not failed
    assert unresolved == 0 and nonbipartite == {4: 0, 5: 3060}[size]
    assert covered + unresolved + nonbipartite == comb(N, size)
    print(
        f"{size} exceptions: {covered} certified, {nonbipartite} nonbipartite, "
        f"{unresolved} unresolved bipartite; {mixed} orbits use a mixture."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", type=int, choices=[4, 5])
    args = parser.parse_args()
    perms = symmetries()
    data = json.loads(gzip.decompress(DATA.read_bytes())) if DATA.exists() else {}
    if args.generate:
        s = args.generate
        data[str(s)] = generate(s, perms)
        DATA.write_bytes(
            gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0)
        )
    if not args.generate:
        assert set(data) == {"4", "5"}
    for key, entry in sorted(data.items()):
        verify(int(key), entry, perms)


if __name__ == "__main__":
    main()
