"""Price every four-root balance equality on the diagonal Clebsch relaxation."""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import lcm

import numpy as np
from clebsch_marginal import WITNESS, histogram
from paired_six import (
    adjacency,
    coefficients,
    colored_states,
    cuts,
    first,
    second,
    slots,
)
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
from sympy import Matrix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--discover", action="store_true", help="reconstruct the exact diagonal witness"
    )
    parser.add_argument(
        "--four-root-bound",
        action="store_true",
        help="price three- and four-root switches and certify the resulting upper bound",
    )
    parser.add_argument(
        "--vertex",
        action="store_true",
        help="add all five-root vertex stability rows to the four-root bound",
    )
    args = parser.parse_args()
    if args.vertex and not args.four_root_bound:
        parser.error("--vertex requires --four-root-bound")
    discover = args.discover
    graphs = [g for red, g in colored_states() if red == 0]
    hist = histogram(graphs)
    keep = np.flatnonzero(hist)
    diagonal = np.flatnonzero(first == second)
    equal, surplus, objective, switches, profiles, comparison = [], [], [], [], [], []
    i, j, k, l, u, v = slots
    roots = [i, j, k, l]
    four_cols = []
    for idx in keep:
        g = graphs[idx]
        adj = adjacency(6, g)
        a = np.array([[(adj[x] >> y) & 1 for y in range(6)] for x in range(6)])
        mask = sum(
            a[x, y] << (b * (b - 1) // 2 + h)
            for b, y in enumerate(roots)
            for h, x in enumerate(roots[:b])
        )
        _, loss, _, ge, old, policies = coefficients(g)
        objective.extend(loss[diagonal])
        switches.append(np.asarray(ge)[15:, diagonal])
        profiles.append(np.asarray(old)[:, diagonal])
        comparison.append(policies)
        for c in cuts:
            code = 8 * mask + sum((c[x] ^ c[i]) << b for b, x in enumerate(roots[1:]))
            fresh = a[u, v] * (c[u] == c[v])
            anchored = a[i, u] * (c[i] == c[u])

            def grouped(values, code):
                return np.bincount(code, weights=values, minlength=512).astype(int)

            if args.four_root_bound:
                cells = [
                    2 * sum(a[r, x] << j for j, r in enumerate(roots)) + (c[x] ^ c[i])
                    for x in (u, v)
                ]
                x, y = cells
                index = 1024 * code + 32 * np.minimum(x, y) + np.maximum(x, y)
                good = (a[u, v] == 1) & (x != y)
                four_cols.append((index[good], 1 - 2 * (c[u[good]] == c[v[good]])))
            equal.append(grouped(anchored - fresh, code))
            surplus.append(grouped(a[i, u] - 2 * fresh, code))
    obj = np.array(objective)
    group = np.repeat(np.arange(len(keep)), len(cuts))
    marg = csr_matrix((np.ones(len(obj), dtype=int), (group, np.arange(len(obj)))))
    eq = vstack([marg, csr_matrix(np.array(equal).T)], format="csr")
    scale = 1440
    rhs = np.r_[hist[keep], np.zeros(512, dtype=int)]
    rules = np.asarray(comparison).transpose(1, 2, 0)
    old = np.concatenate(profiles, axis=1)
    rows = np.vstack(
        [
            np.array(surplus).T,
            np.concatenate(switches, axis=1),
            *(rules[t, r, group] - old[t] for t in range(3) for r in range(128)),
        ]
    )
    # Every three-root switching on the diagonal uses one of at most
    # 16 cells. Collect signed edge weights once, then price all masks.
    values = {}
    programs = {}
    for code in (0, 1, 3):
        profiles_ok = [
            p
            for p in range(8)
            if not any(
                code & (1 << (b * (b - 1) // 2 + h)) and p & (1 << h) and p & (1 << b)
                for b in range(3)
                for h in range(b)
            )
        ]
        cells = [2 * p + c for p in profiles_ok for c in range(2)]
        pairs = list(combinations(cells, 2))
        cut = np.arange(1 << (len(cells) - 1))[:, None]
        x, y = np.array([(cells.index(x), cells.index(y)) for x, y in pairs]).T
        programs[code] = ((cut >> x) ^ (cut >> y)) & 1
        for colour in range(4):
            values[code, colour] = np.zeros((len(pairs), len(obj)), dtype=np.int16)
    for pos, idx in enumerate(keep):
        adj = adjacency(6, graphs[idx])
        a = np.array([[(adj[x] >> y) & 1 for y in range(6)] for x in range(6)])
        ty = a[i, j] + 2 * a[i, k] + 4 * a[j, k]
        pu, pv = [a[i, x] + 2 * a[j, x] + 4 * a[k, x] for x in (u, v)]
        for ci, c in enumerate(cuts):
            colour = (c[i] ^ c[j]) + 2 * (c[i] ^ c[k])
            x, y = 2 * pu + (c[u] ^ c[i]), 2 * pv + (c[v] ^ c[i])
            signed = a[u, v] * (1 - 2 * (c[u] == c[v]))
            counts = np.bincount(
                (ty * 4 + colour) * 256 + 16 * np.minimum(x, y) + np.maximum(x, y),
                weights=signed,
                minlength=8192,
            ).reshape(8, 4, 16, 16)
            for code in (0, 1, 3):
                cells = [
                    cell
                    for cell in range(16)
                    if not any(
                        code & (1 << (b * (b - 1) // 2 + h))
                        and cell & (2 << h)
                        and cell & (2 << b)
                        for b in range(3)
                        for h in range(b)
                    )
                ]
                xx, yy = np.array(list(combinations(cells, 2))).T
                for pat in range(4):
                    values[code, pat][:, pos * len(cuts) + ci] = counts[
                        code, pat, xx, yy
                    ]
    programs = {k: v.astype(float) for k, v in programs.items()}
    if args.four_root_bound:
        four = csr_matrix(
            (
                np.concatenate([v for _, v in four_cols]),
                (
                    np.concatenate([k for k, _ in four_cols]),
                    np.repeat(np.arange(len(obj)), [len(k) for k, _ in four_cols]),
                ),
            ),
            shape=(512 * 1024, len(obj)),
        )
        four.eliminate_zeros()
        local = None
        if args.vertex:
            from vertex_stability import matrix

            local = matrix([graphs[idx] for idx in keep])
        settle_four(eq, rhs, obj, rows, values, programs, four, local)
        return
    path = WITNESS.with_name("clebsch_diagonal_witness.json")
    target = Fraction(81, 1000)
    eq = vstack(
        [eq, csr_matrix(target.denominator * obj - target.numerator * scale)],
        format="csr",
    )
    rhs = np.r_[rhs, 0]
    if discover:
        chosen = set()
        base_rows = len(rows)
        while True:
            sol = linprog(
                -obj / scale,
                A_eq=eq,
                b_eq=rhs / 16**6,
                A_ub=-csr_matrix(rows),
                b_ub=np.zeros(len(rows)),
                bounds=(0, None),
                method="highs",
            )
            if not sol.success:
                raise RuntimeError(sol.message)
            additions = []
            for (code, pat), block in values.items():
                costs = programs[code] @ (block @ sol.x)
                ix = int(np.argmin(costs))
                if costs[ix] < -1e-7 and (code, pat, ix) not in chosen:
                    chosen.add((code, pat, ix))
                    additions.append(programs[code][ix].astype(int) @ block)
            if not additions:
                break
            rows = np.vstack([rows, *additions])
        print(
            f"Added {len(rows) - base_rows} separated three-root switch rows",
            flush=True,
        )
        support = np.flatnonzero(sol.x > 1e-10)
        tight = np.flatnonzero(abs(rows @ sol.x) < 1e-7)
        mat = np.vstack([eq[:, support].toarray(), rows[tight][:, support]])
        b = np.r_[rhs, np.zeros(len(tight), dtype=int)]
        # Normalize rows for pivot selection. Subsequent reconstruction and
        # checks use the original integer matrix.
        norm = np.maximum(1, np.max(abs(mat), axis=1))
        _, _, order = qr((mat / norm[:, None]).T, pivoting=True, mode="economic")
        basis = order[: len(support)]
        solution = Matrix(mat[basis].tolist()).inv() * Matrix(b[basis].tolist()) / 16**6
        weights = [Fraction(int(x.p), int(x.q)) for x in solution]
    else:
        entries = json.loads(path.read_text())
        by_pair = {int(p): i for i, p in enumerate(diagonal)}
        support = np.array(
            [k // len(first) * len(cuts) + by_pair[k % len(first)] for k, _ in entries]
        )
        weights = [Fraction(w) for _, w in entries]
    assert min(weights) > 0 and sum(weights) == 1 and len(set(support)) == len(support)
    den = lcm(*(w.denominator for w in weights))
    nums = np.array([int(w * den) for w in weights], dtype=object)
    assert (
        eq[:, support].toarray().astype(object) @ nums * 16**6
        == rhs.astype(object) * den
    ).all()
    assert min(rows[:, support].astype(object) @ nums) >= 0
    total = 0
    for (code, pat), block in values.items():
        pair_weights = block[:, support].astype(object) @ nums
        gains = programs[code].astype(int).astype(object) @ pair_weights
        assert min(gains) >= 0, (code, pat, min(gains))
        total += len(gains)
    if discover:
        entries = [
            [int(g // len(cuts) * len(first) + diagonal[g % len(cuts)]), str(w)]
            for g, w in zip(support, weights)
        ]
        path.write_text(json.dumps(entries, indent=2) + "\n")
    print(
        f"Exact {target} diagonal witness: {len(support)} columns, all {total} "
        "three-root switch masks pass, all 512 four-root balance and 512 degree rows pass."
    )


def settle_four(eq, rhs, obj, rows, values, programs, four, local):
    scale = 1440
    chosen = set()
    if local is not None:
        # Root relabellings can give identical rows. Enforce every distinct
        # five-root vertex stability row in the LP from the first iteration.
        seen = set()
        extra = []
        for row in local:
            key = (row.indices.tobytes(), row.data.tobytes())
            if row.nnz and key not in seen:
                seen.add(key)
                extra.append(row.toarray().ravel())
        rows = np.vstack([rows, *extra])
        print(
            f"Enforced {len(extra)} distinct five-root vertex-stability rows",
            flush=True,
        )
    for it in range(25):
        sol = linprog(
            -obj / scale,
            A_eq=eq,
            b_eq=rhs / 16**6,
            A_ub=-csr_matrix(rows),
            b_ub=np.zeros(len(rows)),
            bounds=(0, None),
            method="highs",
        )
        if not sol.success:
            raise RuntimeError(sol.message)
        # Round a dual solution, then evaluate its residual on every column.
        wi = [
            Fraction(-min(0.0, m) * scale).limit_denominator(100000)
            for m in sol.ineqlin.marginals
        ]
        we = [
            Fraction(m * scale).limit_denominator(100000) for m in sol.eqlin.marginals
        ]
        den = lcm(*(w.denominator for w in wi + we))
        residual = obj.astype(object) * den
        for w, row in zip(wi, rows):
            if w:
                residual += int(w * den) * row.astype(object)
        for w, row in zip(we, eq):
            if w:
                residual[row.indices] += int(w * den) * row.data.astype(object)
        bound = (
            Fraction(int(max(residual)), den)
            - sum(w * int(b) for w, b in zip(we, rhs)) / 16**6
        ) / scale
        print(
            f"round {it}, exact upper rounded outward {((bound * 10**9).__ceil__())}/1000000000",
            flush=True,
        )
        if bound <= Fraction(2, 25) or it == 24:
            break
        additions = []
        for (code, pat), block in values.items():
            costs = programs[code] @ (block @ sol.x)
            ix = int(costs.argmin())
            if costs[ix] < -1e-7 and (3, code, pat, ix) not in chosen:
                additions.append(
                    (
                        costs[ix],
                        (3, code, pat, ix),
                        programs[code][ix].astype(int) @ block,
                    )
                )
        scores = (four @ sol.x).reshape(512, 32, 32)
        for code, upper in enumerate(scores):
            if upper.min() >= -1e-8:
                continue
            mat = upper + upper.T
            best = 0
            best_bits = None
            for seed in (0, 0x55555555, 0x33333333, 0x79B93AD4):
                bits = ((seed >> np.arange(32)) & 1).astype(int)
                for _ in range(64):
                    sign = 1 - 2 * bits
                    gains = sign * (mat @ sign)
                    v = int(gains.argmin())
                    if gains[v] >= -1e-8:
                        break
                    bits[v] ^= 1
                score = bits @ mat @ (1 - bits)
                if score < best - 1e-7:
                    best, best_bits = score, bits
            if best_bits is None:
                continue
            key = (4, code, int(best_bits @ (1 << np.arange(32))))
            if key in chosen:
                continue
            gate = np.bitwise_xor.outer(best_bits, best_bits).ravel()
            row = np.asarray(four[code * 1024 : (code + 1) * 1024].T @ gate).ravel()
            additions.append((best, key, row))
        if not additions:
            break
        selected = sorted(additions, key=lambda item: item[0])[:32]
        chosen.update(key for _, key, _ in selected)
        rows = np.vstack([rows, *[row for _, _, row in selected]])


if __name__ == "__main__":
    main()
