"""Six i.i.d. vertex slots, two independent active cuts at a weighted extremizer.

Each column symmetrizes over vertex order, cut complements and cut exchange.
Rows are integer sample sums. SciPy proposes multipliers. The final upper
bound for the specified rows is verified entrywise with integer arithmetic.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import lcm

import networkx as nx
import numpy as np
from check import adjacency, colored_states, encoded
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

N = 6
cuts = np.array([[(mask >> v) & 1 for v in range(N)] for mask in range(0, 64, 2)])
same = cuts[:, :, None] == cuts[:, None, :]
first, second = np.triu_indices(len(cuts))
slots = np.array(list(permutations(range(N)))).T


def coefficients(edges, with_blocks=False):
    graph = adjacency(N, edges)
    a = np.array([[(graph[u] >> v) & 1 for v in range(N)] for u in range(N)])
    i, j, k, l, u, v = slots
    active = same * a
    # Scores in units of 1/(2*6!). Every row includes both cut orders.
    density = np.full(len(first), 2 * a[u, v].sum())
    costs = active[:, u, v].sum(axis=1)
    loss = costs[first] + costs[second]
    equalities, inequalities = [], []

    def pair_sum(matrix):
        return matrix[first, second] + matrix[second, first]

    # Root 0 has expected active monochromatic degree B under the
    # balancing distribution. The disjoint edge on slots 4,5 costs B.
    delta = active[:, i, u] - active[:, u, v]
    surplus = a[i, u] - 2 * active[:, u, v]
    # Flags use four roots and only the independent second cut.
    flags = [
        a[i, j],
        a[i, j] * a[k, l],
        a[i, j] * a[j, k] * a[k, l],
        a[i, k] * a[i, l],
        (1 - a[i, j]) * a[i, k] * a[j, l],
    ]
    for flag in flags:
        for pattern in (same[:, i, j], same[:, k, l], same[:, i, j] & same[:, k, l]):
            feature = (flag * pattern).T
            equalities.append(pair_sum(delta @ feature))
            inequalities.append(pair_sum(surplus @ feature))

    # Flip one profile cell in an optimal cut. A profile uses its old
    # colour, the second cut, and adjacency to two roots. Complement-
    # invariant colours are specified relative to the first root.
    for bits in range(16):
        touches = []
        for x in (u, v):
            adj = (a[i, x] == (bits & 1)) & (a[j, x] == ((bits >> 1) & 1))
            own = same[:, i, x] == ((bits >> 2) & 1)
            other = same[:, i, x] == ((bits >> 3) & 1)
            touches.append((adj * own, other))
        au, bu = touches[0]
        av, bv = touches[1]
        gain = a[u, v] - 2 * active[:, u, v]
        # Exactly one endpoint is flipped. Adding the two memberships
        # and subtracting twice the intersection computes XOR.
        changed = (
            (gain * au) @ bu.T + (gain * av) @ bv.T - 2 * (gain * au * av) @ (bu & bv).T
        )
        inequalities.append(pair_sum(changed))

    if with_blocks:
        from block_cover import rows

        for row in rows(a, cuts, slots):
            inequalities.append(row[first] + row[second])

    # Compare the active cut to every binary adjacency-profile rule on three
    # roots. Complementing a rule preserves its cost, so bit 7 may be zero.
    root_type = a[i, j] + 2 * a[i, k] + 4 * a[j, k]
    pu = a[i, u] + 2 * a[j, u] + 4 * a[k, u]
    pv = a[i, v] + 2 * a[j, v] + 4 * a[k, v]
    root_costs, rule_costs = [], []
    for code in (0, 1, 3):
        mask = root_type == code
        old = active[:, u, v] @ mask.astype(int)
        root_costs.append(old[first] + old[second])
        rule_costs.append(
            [
                2
                * int(
                    (a[u, v] * mask * (((rule >> pu) & 1) == ((rule >> pv) & 1))).sum()
                )
                for rule in range(128)
            ]
        )
    return density, loss, equalities, inequalities, root_costs, rule_costs


def extension_matrix(graphs):
    """Count six-subsets per seven-vertex type, with an independent atlas."""
    canonical = {}
    for idx, e in enumerate(graphs):
        graph = adjacency(6, e)
        for perm in permutations(range(6)):
            canonical[encoded(graph, perm)] = idx
    counts = []
    for graph in nx.graph_atlas_g():
        if len(graph) != 7 or any(nx.triangles(graph).values()):
            continue
        col = [0] * len(graphs)
        adj = [sum(1 << w for w in graph[v]) for v in range(7)]
        for vertices in combinations(range(7), 6):
            col[canonical[encoded(adj, vertices)]] += 1
        counts.append(col)
    assert len(counts) == 107
    return np.array(counts).T


def solve_band(columns, extensions, lo, hi, finite=False, published=False):
    scale = 1440
    d, loss, eq, ge, old, policies = zip(*columns)
    d, loss, eq, ge, old = [
        np.concatenate(block, axis=-1) for block in (d, loss, eq, ge, old)
    ]
    rules = np.asarray(policies).transpose(1, 2, 0)
    ncol, nbase = len(d), len(columns)
    nseven = extensions.shape[1]
    count = ncol // nbase
    groups = np.repeat(np.arange(nbase), count)
    marginal = csr_matrix(
        (np.full(ncol, 7), (groups, np.arange(ncol))), shape=(nbase, ncol)
    )
    balance = csr_matrix(eq if not finite else np.empty((0, ncol), dtype=int))

    def pad(rows):
        return hstack([csr_matrix(rows), csr_matrix((len(rows), nseven))], format="csr")

    equal = vstack(
        [
            hstack([balance, csr_matrix((balance.shape[0], nseven))]),
            hstack([marginal, -csr_matrix(extensions)]),
        ],
        format="csr",
    )
    lower = lo.denominator * d - lo.numerator * scale
    upper = hi.numerator * scale - hi.denominator * d
    base = list(ge if not finite else ge[15:]) + [lower, upper]
    if published:
        # BCL global bound and isolated-vertex padding of the sparse tail,
        # both expressed in ordered-edge units.
        assert lo >= Fraction(1243, 5000)
        base += [4 * scale - 47 * loss, 400 * d - 1243 * loss]
    chosen = set()
    normal = hstack([csr_matrix(np.ones((1, ncol))), csr_matrix((1, nseven))])
    obj = np.r_[loss, np.zeros(nseven, dtype=int)]
    eq_size = np.maximum(1, abs(equal).max(axis=1).toarray().ravel())
    while True:
        rows = np.array(
            base + [rules[t, r, groups] - old[t] for t, r in sorted(chosen)]
        )
        size = np.maximum(1, np.max(np.abs(rows), axis=1))
        result = linprog(
            -obj / scale,
            A_ub=-pad(rows / size[:, None]),
            b_ub=np.zeros(len(rows)),
            A_eq=vstack([normal, equal.multiply(1 / eq_size[:, None])]),
            b_eq=[1] + [0] * equal.shape[0],
            bounds=(0, None),
            method="highs",
        )
        if not result.success:
            raise RuntimeError(result.message)
        z = result.x[:ncol]
        y = np.bincount(groups, weights=z, minlength=nbase)
        slack = rules @ y - (old @ z)[:, None]
        new = {
            (t, int(np.argmin(row))) for t, row in enumerate(slack) if min(row) < -1e-6
        } - chosen
        if not new:
            break
        chosen.update(new)
    # For any feasible point, adding positive inequality rows and arbitrary
    # equality rows to the objective bounds it by the two column maxima.
    weights = [
        Fraction(max(0.0, -m) * scale / s).limit_denominator(1000000)
        for m, s in zip(result.ineqlin.marginals, size)
    ]
    weights += [
        Fraction(m * scale / s).limit_denominator(1000000)
        for m, s in zip(result.eqlin.marginals[1:], eq_size)
    ]
    den = lcm(*(x.denominator for x in weights))
    cert = obj.astype(object) * den
    for w, row in zip(weights[: len(rows)], rows):
        if w:
            cert[:ncol] += int(w * den) * row.astype(object)
    for w, row in zip(weights[len(rows) :], equal):
        if w:
            cert[row.indices] += int(w * den) * row.data.astype(object)
    exact = Fraction(int(max(cert[:ncol]) + max(cert[ncol:])), scale * den)
    print(
        f"d=[{lo},{hi}] finite={finite}, rules={len(chosen)}, "
        f"ordered mono upper {float(exact):.10f}, LP {-result.fun:.10f}, "
        f"upper rounded outward {((exact * 10**8).__ceil__())}/100000000",
        flush=True,
    )


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--block-cover",
        action="store_true",
        help="include the four-root disjoint-bipartite-block inequalities",
    )
    parser.add_argument(
        "--published-bounds",
        action="store_true",
        help="include BCL and sparse-tail padding",
    )
    args = parser.parse_args()
    with_blocks = args.block_cover
    graphs = [e for red, e in colored_states() if red == 0]
    cols = [coefficients(e, with_blocks) for e in graphs]
    ext = extension_matrix(graphs)
    print(
        f"{len(graphs)} six-vertex types, {len(first) * len(graphs)} paired columns, "
        f"{ext.shape[1]} seven-vertex types",
        flush=True,
    )
    for lo, hi in [
        (Fraction(1243, 5000), Fraction(3197, 10000)),
        (Fraction(1243, 5000), Fraction(1, 4)),
        (Fraction(3, 10), Fraction(3197, 10000)),
    ]:
        solve_band(cols, ext, lo, hi, published=args.published_bounds)
    for m in range(91, 100):
        solve_band(
            cols,
            ext,
            Fraction(2 * m, 625),
            Fraction(2 * m, 625),
            finite=True,
            published=args.published_bounds,
        )


if __name__ == "__main__":
    main()
