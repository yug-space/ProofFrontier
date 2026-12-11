"""Exact variation certificate from localized degree and codegree moments."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from paired_six import extension_matrix
from rooted_variation import (
    PAIRS,
    adjacency,
    colored_states,
    histogram,
    policy_rows,
    root_types,
    slots,
)
from scipy.optimize import linprog


def moment_columns(graph):
    """Six-slot estimates of nonnegative expectations that vanish on uniform Clebsch."""
    a = np.array([[(r >> j) & 1 for j in range(6)] for r in adjacency(6, graph)])
    i, j, k, l, u, v = slots
    roots = (i, j, k, l)
    code = sum(a[roots[x], roots[y]] << h for h, (x, y) in enumerate(PAIRS))
    # Conditional on the first four slots, u and v independently sample
    # the same centered degree. Squares of sums and differences are valid.
    hu, hv = 16 * a[i, u] - 5, 16 * a[i, v] - 5
    ju, jv = 16 * a[j, u] - 5, 16 * a[j, v] - 5
    rows = []
    for left, right in [(hu, hv), (hu + ju, hv + jv), (hu - ju, hv - jv)]:
        rows.extend(int((left * right)[code == c].sum()) for c in range(64))

    # z is an additional root. The remaining three independent slots estimate
    # (8 q(i,j)-1)^2 (d(i)-q(i,j)) for a nonedge i,j. Last factor is
    # the density of neighbours of i that are not neighbours of j.
    z = k
    h = (
        (8 * a[i, l] * a[j, l] - 1)
        * (8 * a[i, u] * a[j, u] - 1)
        * a[i, v]
        * (1 - a[j, v])
        * (1 - a[i, j])
    )
    profile = a[i, z] + 2 * a[j, z]
    rows.extend(int(h[profile == c].sum()) for c in range(4))
    return rows


CERTIFICATE = Path(__file__).with_name("clebsch_moment_variation.json")


def certify(discover=False):
    graphs = [e for r, e in colored_states() if r == 0]
    counts = histogram(graphs).astype(np.int64)
    p = counts / 16**6
    moments = np.array([moment_columns(e) for e in graphs]).T
    assert (moments @ counts == 0).all()
    # Discard identically zero or duplicate inequalities while retaining exact coefficients.
    moments = np.unique(moments, axis=0)
    moments = moments[np.any(moments, axis=1)]
    n = len(p)
    extension = extension_matrix(graphs)
    A = extension / 7
    num_seven = A.shape[1]
    rules = {c: policy_rows(graphs, c) for c in root_types()}
    if discover:
        chosen = []
        for _ in range(200):
            raw = np.vstack([moments] + [rules[t][r][None, :] for t, r in chosen])
            scale = np.maximum(1, np.max(abs(raw), axis=1))
            # y is a seven-slot law, Ay its six-slot marginal. Minimize positive
            # excess over p, equal to total variation for two probability laws.
            inequality = np.vstack(
                [
                    np.c_[A, -np.eye(n)],
                    np.c_[-(raw / scale[:, None]) @ A, np.zeros((len(raw), n))],
                ]
            )
            sol = linprog(
                np.r_[np.zeros(num_seven), np.ones(n)],
                A_ub=inequality,
                b_ub=np.r_[p, np.zeros(len(raw))],
                A_eq=np.r_[np.ones(num_seven), np.zeros(n)][None, :],
                b_eq=[1],
                bounds=(0, None),
                method="highs",
            )
            if not sol.success:
                raise RuntimeError(sol.message)
            six = A @ sol.x[:num_seven]
            new = []
            for t, matrix in rules.items():
                slack = matrix @ six
                r = int(slack.argmin())
                if slack[r] < -1e-7 and (t, r) not in chosen:
                    new.append((t, r))
            if not new:
                break
            chosen.extend(new)
        else:
            raise RuntimeError("separation did not converge")
        # Any numbers 0 ≤ g_i ≤ 1 give TV(six,p) ≥ g·(six-p). Subtract
        # nonnegative multiples of the graph-valid rows from g, then minimize
        # over the 107 seven-vertex columns. This is valid even after rounding.
        unit = 10**15
        gamma = np.array(
            [round(unit * min(1.0, max(0.0, -x))) for x in sol.ineqlin.marginals[:n]],
            dtype=object,
        )
        weights = np.array(
            [
                round(unit * max(0.0, -x / s))
                for x, s in zip(sol.ineqlin.marginals[n:], scale)
            ],
            dtype=object,
        )
        data = {
            "graphs": graphs,
            "unit": unit,
            "gamma": gamma.tolist(),
            "moment_weights": [
                [i, w] for i, w in enumerate(weights[: len(moments)]) if w
            ],
            "cut_weights": [
                [t, r, w] for (t, r), w in zip(chosen, weights[len(moments) :]) if w
            ],
        }
        print(f"Discovery LP {sol.fun:.10f}")
    else:
        data = json.loads(CERTIFICATE.read_text())
    assert data["graphs"] == list(graphs)
    unit = data["unit"]
    gamma = np.array(data["gamma"], dtype=object)
    assert len(gamma) == n and type(unit) is int and unit > 0
    certificate_rows = []
    multipliers = []
    for i, w in data["moment_weights"]:
        certificate_rows.append(moments[i])
        multipliers.append(w)
    for t, r, w in data["cut_weights"]:
        certificate_rows.append(rules[t][r])
        multipliers.append(w)
    assert all(type(w) is int for w in multipliers) and all(
        type(x) is int for x in gamma
    )
    raw = np.array(certificate_rows, dtype=object)
    weights = np.array(multipliers, dtype=object)
    assert min(gamma) >= 0 and max(gamma) <= unit and min(weights) >= 0
    h = gamma - weights @ raw.astype(object)
    radius = Fraction(int(min(extension.T.astype(object) @ h)), 7 * unit) - Fraction(
        int(gamma @ counts.astype(object)), unit * 16**6
    )
    print(
        f"{len(moments)} distinct moment rows, {len(weights)} positive certificate multipliers"
    )
    print(f"Exact six-slot TV lower bound {radius} ({float(radius):.10f})")
    assert radius > Fraction(4038, 10**6)
    if discover:
        CERTIFICATE.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--discover", action="store_true")
    certify(parser.parse_args().discover)
