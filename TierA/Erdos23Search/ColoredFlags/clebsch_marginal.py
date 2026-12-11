"""Test the paired relaxation with the exact uncoloured Clebsch six-slot marginal."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import factorial, prod
from pathlib import Path

import numpy as np
from paired_six import adjacency, coefficients, colored_states, encoded, first, second
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
from sympy import Matrix


def histogram(graphs):
    canon = {
        encoded(adjacency(6, g), order): i
        for i, g in enumerate(graphs)
        for order in permutations(range(6))
    }
    ret = np.zeros(len(graphs), dtype=int)
    adj = [sum(1 << (i ^ step) for step in (1, 2, 4, 8, 15)) for i in range(16)]
    for vertices in combinations_with_replacement(range(16), 6):
        multiplicity = factorial(6) // prod(
            factorial(k) for k in Counter(vertices).values()
        )
        ret[canon[encoded(adj, vertices)]] += multiplicity
    assert sum(ret) == 16**6
    return ret


WITNESS = Path(__file__).with_name("clebsch_paired_witness.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--discover", action="store_true", help="find and save an exact witness"
    )
    parser.add_argument(
        "--diagonal", action="store_true", help="require both cut patterns to agree"
    )
    args = parser.parse_args()
    if args.discover and args.diagonal:
        parser.error(
            "Use diagonal_balance.py --discover to preserve the full set of diagonal constraints"
        )
    discover = args.discover
    path = (
        WITNESS.with_name("clebsch_diagonal_witness.json") if args.diagonal else WITNESS
    )
    graphs = [g for red, g in colored_states() if red == 0]
    hist = histogram(graphs)
    keep = np.flatnonzero(hist)
    cols = [coefficients(graphs[j]) for j in keep]
    d, loss, eq, ge, old, rules = zip(*cols)
    d, loss, eq, ge, old = [np.concatenate(x, axis=-1) for x in (d, loss, eq, ge, old)]
    rules = np.asarray(rules).transpose(1, 2, 0)
    width = len(first)
    group = np.repeat(np.arange(len(keep)), width)
    marg = csr_matrix((np.ones(len(d), dtype=int), (group, np.arange(len(d)))))
    eq = vstack([marg, csr_matrix(eq)], format="csr")
    target = Fraction(81, 1000)
    eq = vstack(
        [eq, csr_matrix(target.denominator * loss - target.numerator * 1440)],
        format="csr",
    )
    rhs = np.r_[hist[keep] / 16**6, np.zeros(eq.shape[0] - len(keep))]
    if discover:
        chosen = set()
        while True:
            rows = np.array(
                list(ge) + [rules[t, r, group] - old[t] for t, r in sorted(chosen)]
            )
            sol = linprog(
                -loss / 1440,
                A_eq=eq,
                b_eq=rhs,
                A_ub=-csr_matrix(rows),
                b_ub=np.zeros(len(rows)),
                bounds=(0, None),
                method="highs-ds",
            )
            if not sol.success:
                raise RuntimeError(sol.message)
            slack = rules @ (hist[keep] / 16**6) - (old @ sol.x)[:, None]
            new = {
                (t, int(np.argmin(row)))
                for t, row in enumerate(slack)
                if min(row) < -1e-6
            } - chosen
            if not new:
                break
            chosen.update(new)
        # Recover a rational point on the same face, then verify all rows even
        # if numerical rank selection picked a different face.
        support = np.flatnonzero(sol.x > 1e-10)
        tight = np.flatnonzero(abs(rows @ sol.x) < 1e-7)
        mat = np.vstack([eq[:, support].toarray(), rows[tight][:, support]])
        rhs_int = np.r_[hist[keep], np.zeros(len(mat) - len(keep), dtype=int)]
        _, _, idx = qr(mat.T.astype(float), pivoting=True, mode="economic")
        basis = idx[: len(support)]
        vec = (
            Matrix(mat[basis].tolist()).inv() * Matrix(rhs_int[basis].tolist()) / 16**6
        )
        z = np.array([Fraction(int(x.p), int(x.q)) for x in vec], dtype=object)
    else:
        entries = json.loads(path.read_text())
        support = np.array([i for i, _ in entries], dtype=int)
        z = np.array([Fraction(w) for _, w in entries], dtype=object)
    assert (
        len(set(support)) == len(support)
        and min(support) >= 0
        and max(support) < len(loss)
    )
    if args.diagonal:
        assert (first[support % width] == second[support % width]).all()
    assert min(z) >= 0 and sum(z) == 1
    assert list(eq[:, support].toarray().astype(object) @ z) == [
        Fraction(int(k), 16**6) for k in hist[keep]
    ] + [0] * (eq.shape[0] - len(keep))
    assert min(ge[:, support].astype(object) @ z) >= 0
    exact_hist = np.array([Fraction(int(k), 16**6) for k in hist[keep]], dtype=object)
    assert (
        rules.astype(object) @ exact_hist
        >= (old[:, support].astype(object) @ z)[:, None]
    ).all()
    loss_val = (loss[support] @ z) / 1440
    assert (d[support] @ z) / 1440 == Fraction(5, 16)
    assert loss_val == target and Fraction(2, 25) < target < Fraction(4, 47)
    if discover:
        path.write_text(
            json.dumps([[int(i), str(w)] for i, w in zip(support, z)], indent=2) + "\n"
        )
    print(
        f"Clebsch marginal: {len(keep)} occupied graph types, {len(support)} positive columns, "
        f"exact feasible ordered loss {loss_val} ({float(loss_val):.9f}); target 2/25",
        flush=True,
    )


if __name__ == "__main__":
    main()
