"""Exact minimum balanced prism defect for a triangle-free graph and fixed shore labels."""

import argparse
from fractions import Fraction


def minimize(weights, edges, left, right):
    """Return the exact unordered defect and the masses on the first shore."""
    n = len(weights)
    if len(left) != n or len(right) != n or any(color not in range(4) for color in (*left, *right)):
        raise ValueError("Supply one label from 0 through 3 per vertex on each shore")
    if any(type(w) is not int or w < 0 for w in weights):
        raise ValueError("Weights must be nonnegative integers")
    edges = {tuple(sorted(edge)) for edge in edges}
    neighbors = [set() for _ in weights]
    for i, j in edges:
        if not 0 <= i < j < n:
            raise ValueError("Edges must join distinct vertices of the graph")
        neighbors[i].add(j)
        neighbors[j].add(i)
    if any(neighbors[i] & neighbors[j] for i, j in edges):
        raise ValueError("The split-clique reduction requires a triangle-free graph")

    # Scale by four so the endpoints of each feasible interval and its midpoint
    # are integers. Fraction arithmetic at the stationary point gives an exact real minimum.
    caps = [4 * w for w in weights]
    half = sum(caps) // 2
    constraints = [(i, j, left[i] == left[j], right[i] == right[j],
                    left[i] != right[j], right[i] != left[j]) for i, j in edges]

    def cost(x):
        loss = 0
        for i, j, a, b, c, d in constraints:
            xi, xj = x[i], x[j]
            yi, yj = caps[i] - xi, caps[j] - xj
            loss += a * xi * xj + b * yi * yj + c * xi * yj + d * yi * xj
        return loss

    best = None
    witness = None

    def record(x, loss):
        nonlocal best, witness
        if best is None or loss < best:
            best, witness = loss, x.copy()

    def segment(x, i, j, rest):
        lo, hi = max(0, rest - caps[j]), min(caps[i], rest)
        if lo > hi:
            return
        mid = (lo + hi) // 2
        for t in (lo, hi):
            x[i], x[j] = t, rest - t
            loss = cost(x)
            record(x, loss)
            if t == lo:
                lower_cost = loss
            else:
                upper_cost = loss
        if hi == lo:
            return
        x[i], x[j] = mid, rest - mid
        mid_cost = cost(x)
        # Interpolate in u=(t-mid)/(hi-mid) on [-1,1].
        twice_a = lower_cost + upper_cost - 2 * mid_cost
        twice_b = upper_cost - lower_cost
        if twice_a > 0 and abs(twice_b) < 2 * twice_a:
            u = Fraction(-twice_b, 2 * twice_a)
            t = mid + (hi - mid) * u
            x[i], x[j] = t, rest - t
            record(x, mid_cost + Fraction(twice_b, 4) * u)

    active = [i for i in range(n) if caps[i]]
    # All fractional vertices form a clique at some global minimum.
    candidates = [(i,) for i in active] + [(i, j) for i, j in edges if caps[i] and caps[j]]
    for partial in candidates:
        whole = [v for v in active if v not in partial]
        for mask in range(1 << len(whole)):
            x = [0] * n
            for k, v in enumerate(whole):
                if mask >> k & 1:
                    x[v] = caps[v]
            rest = half - sum(x)
            if len(partial) == 1:
                i = partial[0]
                if 0 <= rest <= caps[i]:
                    x[i] = rest
                    record(x, cost(x))
            else:
                segment(x, *partial, rest)
            if best == 0:
                break
        if best == 0:
            break
    if not active:
        return Fraction(0), [Fraction(0)] * n
    assert cost(witness) == best and sum(witness) == half
    return Fraction(best, 16), [Fraction(t, 4) for t in witness]


def from_graph6(code, n):
    if not 0 < n <= 62 or len(code) != 1 + (n * (n - 1) // 2 + 5) // 6 or ord(code[0]) != n + 63:
        raise ValueError("Supply a short graph6 string with the same order as the weights")
    data = [ord(c) - 63 for c in code[1:]]
    if any(x not in range(64) for x in data):
        raise ValueError("Invalid graph6 character")
    return [(i, j) for k, (i, j) in enumerate((i, j) for j in range(n) for i in range(j))
            if (data[k // 6] >> (5 - k % 6)) & 1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph6")
    for arg in ("weights", "left", "right"):
        parser.add_argument(arg, type=lambda s: list(map(int, s.split(","))))
    args = parser.parse_args()
    edges = from_graph6(args.graph6, len(args.weights))
    optimum, allocation = minimize(args.weights, edges, args.left, args.right)
    print(f"Minimum unordered defect {optimum}")
    print("First-shore masses " + ", ".join(map(str, allocation)))
