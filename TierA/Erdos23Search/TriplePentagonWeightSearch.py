"""Heuristic local search on the normalized weight simplex, for reproducibility."""

import argparse
import itertools
import random

import numpy as np
from scipy.optimize import minimize
from threadpoolctl import threadpool_limits
from TriplePentagonObstruction import CASES, graph, restricted_states


def random_join(rng):
    adjacent = [0] * 15

    def add(u, v):
        adjacent[u] |= 1 << v
        adjacent[v] |= 1 << u

    for i in range(15):
        add(i, 5 * (i // 5) + (i + 1) % 5)
    pairs = list(itertools.combinations(range(15), 2))
    joining = [(i, j) for i, j in pairs if i // 5 != j // 5]
    rng.shuffle(joining)
    for i, j in joining:
        if not adjacent[i] & adjacent[j]:
            add(i, j)
    return [(i, j) for i, j in pairs if adjacent[i] >> j & 1]


def local_search(edges, masks, rng, initial):
    u, v = np.array(edges).T
    lost = ((masks[:, None] >> u ^ masks[:, None] >> v) & 1) == 0
    matrices = np.zeros((501, 15, 15))
    matrices[:-1, u, v] = lost
    matrices[:-1, v, u] = lost
    matrices[-1, u, v] = matrices[-1, v, u] = 1
    w = (
        rng.dirichlet(np.full(15, 0.65))
        if initial is None
        else 0.87 * initial + 0.13 * rng.dirichlet(np.ones(15))
    )

    def constraints(y):
        totals = 0.5 * (matrices @ y[:-1]) @ y[:-1]
        return np.r_[
            totals[:-1] - y[-1], 2 * totals[-1] - 0.249, 0.3196 - 2 * totals[-1]
        ]

    def derivative(y):
        slopes = matrices @ y[:-1]
        return np.column_stack(
            (
                np.vstack((slopes[:-1], 2 * slopes[-1], -2 * slopes[-1])),
                np.r_[-np.ones(500), 0, 0],
            )
        )

    result = minimize(
        lambda y: -y[-1],
        np.r_[w, 0.02],
        method="SLSQP",
        jac=lambda _: np.r_[np.zeros(15), -1],
        constraints=[
            {
                "type": "eq",
                "fun": lambda y: y[:-1].sum() - 1,
                "jac": lambda _: np.r_[np.ones(15), 0],
            },
            {"type": "ineq", "fun": constraints, "jac": derivative},
        ],
        bounds=[(0.0001, 1)] * 15 + [(0, 1)],
        options={"ftol": 1e-10, "maxiter": 100},
    )
    w = result.x[:-1]
    density = 2 * (w[u] * w[v]).sum()
    cost = (lost @ (w[u] * w[v])).min()
    return cost, w, density


def search(samples, starts):
    rng = np.random.default_rng(23)
    template_rng = random.Random(23)
    masks = np.array(list(restricted_states()))
    templates = [graph(case["joins"]) for case in CASES] + [
        random_join(template_rng) for _ in range(samples)
    ]
    best = 0
    for index, edges in enumerate(templates):
        local_best = 0
        initial = None
        for attempt in range(starts):
            value, w, density = local_search(
                edges, masks, rng, initial if attempt % 3 == 2 else None
            )
            if value > local_best:
                local_best = value
                initial = w
            if 0.2486 < density < 0.3197 and value > best:
                best = value
                print(index, attempt, value, density, w.tolist(), flush=True)
    print(
        f"{len(templates) * starts} optimization attempts, largest eligible score {best}."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=300)
    parser.add_argument("--starts", type=int, default=24)
    args = parser.parse_args()
    with threadpool_limits(limits=1):
        search(args.samples, args.starts)
