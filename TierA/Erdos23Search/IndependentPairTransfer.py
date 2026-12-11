"""Exact worst split and a matching two-cut certificate for any independent pair.

Input JSON keys: weights (integers or rational strings), edges (zero-based
vertex pairs), pair. With no argument, replay the sharp 5-cycle example.
"""
import argparse
from fractions import Fraction
import json
from math import lcm
from pathlib import Path


def cut_rows(weights, edges, a, b):
    # Fix one vertex outside the pair to color zero to quotient by complement.
    rest = [i for i in range(len(weights)) if i not in (a, b)]
    adjacent = [[] for _ in weights]
    for i, j in edges:
        adjacent[i].append(j)
        adjacent[j].append(i)
    interior = [(i, j) for i, j in edges if i in rest and j in rest]
    points = {}
    for state in range(1 << max(0, len(rest) - 1)):
        mask = sum(((state >> k) & 1) << v for k, v in enumerate(rest))
        loss = sum(weights[i] * weights[j] for i, j in interior if ((mask >> i) ^ (mask >> j)) & 1 == 0)
        costs = []
        for v in (a, b):
            near = [0, 0]
            for i in adjacent[v]:
                near[(mask >> i) & 1] += weights[i]
            color = int(near[1] < near[0])
            mask |= color << v
            costs.append(near[color])
        points.setdefault((loss, *costs), mask)
    return points


def hull(points):
    """Lower convex boundary after coordinatewise dominance."""
    chain = []
    best_b = None
    for a, b in sorted(points):
        if best_b is not None and b >= best_b:
            continue
        best_b = b
        while len(chain) >= 2:
            x, y = chain[-2]
            u, v = chain[-1]
            if (u-x)*(b-y) > (v-y)*(a-x):
                break
            chain.pop()
        chain.append((a, b))
    return chain


def middle_interval(d0, d1):
    low, high = Fraction(2486, 10000), Fraction(3197, 10000)
    if d0 == d1:
        return (0, 1) if low <= d0 <= high else None
    t0, t1 = sorted(((low - d0) / (d1 - d0), (high - d0) / (d1 - d0)))
    left, right = max(0, t0), min(1, t1)
    return (left, right) if left <= right else None


def normalize(weights, edges, pair):
    w = [Fraction(x) for x in weights]
    n = len(w)
    a, b = pair
    if a == b or min(a, b) < 0 or max(a, b) >= n or min(w) < 0 or sum(w) <= 0:
        raise ValueError("expected positive total mass and two distinct vertices")
    edges = [tuple(sorted(edge)) for edge in edges]
    if (tuple(sorted(pair)) in edges or len(set(edges)) != len(edges)
            or any(i < 0 or j >= n or i == j for i, j in edges)):
        raise ValueError("expected a simple graph and a nonadjacent pair")
    scale = lcm(*(v.denominator for v in w))
    weights = [int(v * scale) for v in w]
    return weights, edges, a, b, scale


def solve(weights, edges, pair, middle=False):
    weights, edges, a, b, scale = normalize(weights, edges, pair)
    mass = weights[a] + weights[b]
    endpoint_weights = []
    for i, j in [(a, b), (b, a)]:
        end = weights.copy()
        end[i], end[j] = weights[a] + weights[b], 0
        endpoint_weights.append(end)
    left, right = 0, 1
    if middle:
        densities = [Fraction(2 * sum(w[i]*w[j] for i, j in edges), sum(w)**2)
                     for w in endpoint_weights]
        interval = middle_interval(*densities)
        if interval is None:
            return dict(intersects_middle_band=False)
        left, right = interval
    # Restrict the two payoff coordinates to the ends of the density interval.
    points = {}
    for (base, u, v), mask in cut_rows(weights, edges, a, b).items():
        x, y = base + mass*u, base + mass*v
        points[((1-left)*x + left*y, (1-right)*x + right*y)] = mask
    chain = hull(points)
    # An upper certificate is a vertex or a segment crossing the diagonal.
    candidates = [(max(c), c, c, Fraction(1)) for c in chain]
    times = {Fraction(0), Fraction(1)}
    for c, d in zip(chain, chain[1:]):
        dx, dy = d[0] - c[0], c[1] - d[1]
        times.add(Fraction(dx, dx + dy))
        p = Fraction(d[0] - d[1], dx + dy)
        if 0 <= p <= 1:
            candidates.append((p*c[0] + (1-p)*d[0], c, d, p))
    upper, c, d, p = min(candidates)
    upper = Fraction(upper)
    # Check the dual against every endpoint pair before any hull pruning.
    lower, t = max((min((1-t)*x + t*y for x, y in points), t) for t in times)
    assert lower == upper
    # Independently reconstruct the two cuts on the original edge list.
    for point in [c, d]:
        mask = points[point]
        costs = [sum(end[u]*end[v] for u, v in edges if ((mask >> u) ^ (mask >> v)) & 1 == 0)
                 for end in endpoint_weights]
        assert tuple((1-s)*costs[0] + s*costs[1] for s in (left, right)) == point
    denom = sum(weights)**2
    return dict(worst_loss=str(upper / scale**2), normalized_loss=str(upper / denom),
                interval=[str(left), str(right)], fraction_of_pair_mass_on_second=str((1-t)*left + t*right), cuts=[points[c], points[d]],
                probability_of_first_cut=str(p), meets_target=25*upper <= denom)


def solve_free_mass(weights, edges, pair):
    """Vary both masses independently while fixing all other vertices."""
    from TriplePentagonTransfer import lower_hull, upper_lines

    w, edges, a, b, scale = normalize(weights, edges, pair)
    background = sum(w) - w[a] - w[b]
    if background == 0:
        return dict(normalized_loss="0", meets_target=True)
    # For fixed combined mass s, each residual coloring has cost base+u*x+v*y.
    # Pareto-dominated rows never reduce the minimum for nonnegative x and y.
    frontier = []
    for base, u, v in sorted(cut_rows(w, edges, a, b)):
        if not any(i <= u and j <= v for _, i, j in frontier):
            frontier.append((base, u, v))
    best = (Fraction(0), Fraction(0))
    for slope, intercept, left, right in lower_hull(upper_lines(frontier)):
        # The derivative changes sign at background - 2*intercept/slope.
        mass = max(left, background - 2*intercept/slope) if slope else left
        if right is not None:
            mass = min(mass, right)
        score = (intercept + slope*mass) / (background + mass)**2
        best = max(best, (score, mass))
    score, mass = best
    # Recompute the fixed-total optimum and its dual cut mixture at this mass.
    trial = [Fraction(q, scale) for q in w]
    trial[a], trial[b] = Fraction(mass, scale), 0
    result = solve(trial, edges, pair)
    assert Fraction(result["normalized_loss"]) == score
    result["combined_pair_mass_at_global_max"] = str(Fraction(mass, scale))
    return result


def barrier_census(evaluate):
    """Replay every missing edge on the three archived cover obstructions."""
    from WeightedCoreCensus import decode

    source = Path(__file__).with_name("counter_mtf_barrier.json")
    results = []
    for row in json.loads(source.read_text()):
        n = row["order"]
        neighbors, edges = decode(row["g6"])
        best, count, in_scope = None, 0, 0
        for a in range(n):
            for b in range(a+1, n):
                if neighbors[a] >> b & 1:
                    continue
                count += 1
                result = evaluate(weights=[1]*n, edges=edges, pair=[a, b])
                if "normalized_loss" not in result:
                    continue
                in_scope += 1
                if best is None or Fraction(result["normalized_loss"]) > Fraction(best["normalized_loss"]):
                    best = dict(pair=[a, b], **result)
        results.append(dict(order=n, catalogue_line=row["line"], pairs=count, in_scope=in_scope, maximum=best))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path, nargs="?")
    parser.add_argument("--middle", action="store_true", help="restrict ordered density to [0.2486,0.3197]")
    parser.add_argument("--free-mass", action="store_true", help="vary both exceptional weights over the full nonnegative quadrant")
    parser.add_argument("--census", action="store_true", help="replay every nonedge in the three archived cover obstructions")
    args = parser.parse_args()
    if args.middle and args.free_mass:
        parser.error("--middle requires a fixed combined mass")
    if args.census and args.instance:
        parser.error("supply either a JSON instance or --census")
    path = args.instance
    instance = json.loads(path.read_text()) if path else dict(
        weights=[1]*5, edges=[(i, (i+1) % 5) for i in range(5)], pair=[0, 2])
    def evaluate(**data):
        return solve_free_mass(**data) if args.free_mass else solve(**data, middle=args.middle)

    result = barrier_census(evaluate) if args.census else evaluate(**instance)
    print(json.dumps(result, indent=2))
