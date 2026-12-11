"""Exchange cut inequalities against an exact integer-weight MaxCut oracle on D17."""

import argparse
import json
import subprocess
from fractions import Fraction
from pathlib import Path

import numpy as np
from challenger_check import dihedral
from challenger_pentagon import neighbours, pentagons
from scipy.optimize import minimize
from threadpoolctl import threadpool_limits

N = 34
R = 17
DENOMINATOR = 10000
GRAPH = dihedral(R, 3264, 313)
EDGES = [(u, v) for u, adj in enumerate(GRAPH) for v in neighbours(adj) if u < v]
U, V = np.asarray(EDGES).T
EDGE_MATRICES = np.zeros((len(EDGES), N, N))
EDGE_MATRICES[np.arange(len(EDGES)), U, V] = 1
EDGE_MATRICES[np.arange(len(EDGES)), V, U] = 1
EDGE_MATRIX = EDGE_MATRICES.sum(axis=0)
LOW = 51 / 175
HIGH = 3197 / 10000


def integerize(w):
    w = np.maximum(w, 0)
    z = DENOMINATOR * w / sum(w)
    a = np.floor(z).astype(int)
    a[np.argsort(a - z)[: DENOMINATOR - sum(a)]] += 1
    return a


class Oracle:
    def __init__(self, path):
        self.proc = subprocess.Popen(
            [path], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        )
        self.cache = {}

    def get(self, a):
        key = tuple(a)
        if key not in self.cache:
            self.proc.stdin.write("16108093951 " + " ".join(map(str, a)) + "\n")
            self.proc.stdin.flush()
            score, mask = map(int, self.proc.stdout.readline().split())
            assert (
                sum(
                    int(a[i] * a[j])
                    for i, j in EDGES
                    if not ((mask >> i ^ mask >> j) & 1)
                )
                == score
            )
            self.cache[key] = (score, mask)
        return self.cache[key]

    def close(self):
        self.proc.stdin.close()
        if self.proc.wait() != 0:
            raise RuntimeError("cut oracle failed")


def orbit(mask):
    for t in range(R):
        for flip in (0, 1):
            # Left multiplication permutes all vertices and preserves the graph.
            word = 0
            for u in neighbours(mask):
                v = (t + (-1) ** flip * (u % R)) % R + R * ((u // R) ^ flip)
                word |= 1 << v
            if word & 1:
                word ^= (1 << N) - 1
            yield word


def cut_matrices(masks):
    data = [[not ((mask >> u ^ mask >> v) & 1) for u, v in EDGES] for mask in masks]
    return np.asarray(data, dtype=float) @ EDGE_MATRICES.reshape(len(EDGES), -1)


def search(binary, runs, rounds, seed):
    rng = np.random.default_rng(seed)
    cycles = list(pentagons(GRAPH))
    oracle = Oracle(binary)
    checked_band = set()
    best = (Fraction(0), None)
    pool = set(orbit(16108093951))
    pool.update(orbit((1 << R) - 1))

    def record(w):
        nonlocal best
        a = integerize(w)
        score, c = oracle.get(a)
        m = int((a[U] * a[V]).sum())
        square = int(a.sum()) ** 2
        if 175 * 2 * m > 51 * square and 10000 * 2 * m < 3197 * square:
            checked_band.add(tuple(a))
            value = Fraction(score, square)
            if value > best[0]:
                best = (
                    value,
                    {"weights": a.tolist(), "deletions": score, "edges": m, "cut": c},
                )
        return score / square, c

    for run in range(runs):
        cyc = cycles[int(rng.integers(len(cycles)))]
        x = rng.dirichlet(np.full(N, rng.choice([0.6, 1.0, 3.0])))
        anchor = np.zeros(N)
        anchor[list(cyc)] = 0.2
        fraction = rng.uniform(0.1, 0.75)
        w = (1 - fraction) * x + fraction * anchor
        if run % 4 == 3 and best[1]:
            near = np.array(best[1]["weights"]) / DENOMINATOR
            w = 0.87 * near + 0.13 * x
        trust = 0.09
        active = set()
        initial, c = record(w)
        pool.update(orbit(c))
        for _ in range(rounds):
            ordered = sorted(pool)
            products = w[U] * w[V]
            bank = np.array(
                [
                    [not ((mask >> u ^ mask >> v) & 1) for u, v in EDGES]
                    for mask in ordered
                ]
            )
            scores = bank @ products
            chosen = [ordered[i] for i in np.argsort(scores, kind="stable")[:36]]
            chosen = sorted(set(chosen) | active)
            matrices = cut_matrices(chosen).reshape(len(chosen), N, N)

            def inequalities(x, matrices=matrices):
                v = x[:-1]
                density = v @ EDGE_MATRIX @ v
                return np.r_[
                    0.5 * (matrices @ v) @ v - x[-1],
                    density - (LOW + 0.00001),
                    (HIGH - 0.00001) - density,
                ]

            def jacobian(x, matrices=matrices):
                v = x[:-1]
                grad = 2 * EDGE_MATRIX @ v
                return np.column_stack(
                    (
                        np.vstack([matrices @ v, grad, -grad]),
                        np.r_[-np.ones(len(matrices)), 0, 0],
                    )
                )

            bounds = [
                (max(0, float(t - trust)), min(1, float(t + trust))) for t in w
            ] + [(0, 1)]
            res = minimize(
                lambda x: -x[-1],
                np.r_[w, initial],
                method="SLSQP",
                jac=lambda x: np.r_[np.zeros(N), -1],
                constraints=[
                    {
                        "type": "eq",
                        "fun": lambda x: sum(x[:-1]) - 1,
                        "jac": lambda x: np.r_[np.ones(N), 0],
                    },
                    {"type": "ineq", "fun": inequalities, "jac": jacobian},
                ],
                bounds=bounds,
                options={"maxiter": 55, "ftol": 1e-9},
            )
            trial = res.x[:-1]
            actual, violated = record(trial)
            new_active = violated if not (violated & 1) else violated ^ ((1 << N) - 1)
            pool.update(orbit(violated))
            active.add(new_active)
            feasible = LOW <= float(trial @ EDGE_MATRIX @ trial) <= HIGH
            if feasible and (
                actual >= initial - 0.0001
                or not LOW <= float(w @ EDGE_MATRIX @ w) <= HIGH
            ):
                moved = np.linalg.norm(trial - w)
                w, initial = trial, actual
                if moved < 2e-5 and res.x[-1] - actual < 1e-6:
                    break
            elif len(active) % 5 == 0:
                trust = max(0.006, trust * 0.8)
        print(
            "run",
            run + 1,
            "exact vectors",
            len(oracle.cache),
            "in upper band",
            len(checked_band),
            "best",
            float(best[0]),
            flush=True,
        )
    oracle.close()
    print(
        json.dumps(
            {
                "seed": seed,
                "runs": runs,
                "rounds": rounds,
                "evaluated": len(oracle.cache),
                "in_gap": len(checked_band),
                "best_ratio": str(best[0]),
                "best": best[1],
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("--runs", type=int, default=12)
    parser.add_argument("--rounds", type=int, default=18)
    parser.add_argument("--seed", type=int, default=2317)
    args = parser.parse_args()
    with threadpool_limits(limits=1):
        search(args.oracle, args.runs, args.rounds, args.seed)
