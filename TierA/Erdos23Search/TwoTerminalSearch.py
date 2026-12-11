"""Verify two-terminal parity obstructions with exact endpoint-product weights."""

import argparse
from fractions import Fraction


def components(n, edges):
    remaining = set(range(2, n))
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    assert all(not adjacency[u] & adjacency[v] for u, v in edges)
    parts = []
    while remaining:
        todo = [min(remaining)]
        seen = set(todo)
        while todo:
            v = todo.pop()
            neighbors = (adjacency[v] & remaining) - seen
            seen.update(neighbors)
            todo.extend(neighbors)
        remaining -= seen
        parts.append(sorted(seen))
    return parts


def conditional(edges, weights, private):
    """Fix terminal zero; choose terminal one's color and all private colors."""
    vertices = [0, 1, *private]
    index = {v: i for i, v in enumerate(vertices)}
    local = [
        (index[u], index[v], weights[u] * weights[v])
        for u, v in edges
        if u in index and v in index
    ]
    result = []
    for parity in (0, 1):
        best = None
        for private_mask in range(1 << len(private)):
            mask = private_mask << 2 | parity << 1
            cost = sum(w for u, v, w in local if ((mask >> u ^ mask >> v) & 1) == 0)
            best = cost if best is None else min(best, cost)
        result.append(best)
    return result


def evaluate(weights, edges):
    assert len(set(edges)) == len(edges) and all(
        0 <= u < v < len(weights) for u, v in edges
    )
    assert all(type(w) is int and w > 0 for w in weights)
    parts = components(len(weights), edges)
    assert len(parts) > 1
    mass = sum(weights[2:])
    terminal_edge = weights[0] * weights[1] if (0, 1) in edges else 0
    actual = [-(len(parts) - 1) * terminal_edge, 0]
    proxy = [Fraction(0), Fraction(0)]
    preferences = []
    for part in parts:
        share = Fraction(sum(weights[v] for v in part), mass)
        inflated = weights.copy()
        for v in part:
            inflated[v] /= share
        branch = conditional(edges, weights, part)
        scaled = conditional(edges, inflated, part)
        preferences.append(tuple(scaled))
        for parity in (0, 1):
            actual[parity] += branch[parity]
            proxy[parity] += share * scaled[parity]
    m = sum(weights[u] * weights[v] for u, v in edges)
    return actual, proxy, m, preferences


def check_pentagons():
    # Edges form u-x-v and u-y-z-v.
    edges = [(0, 2), (1, 2), (0, 3), (3, 4), (1, 4)]
    actual, proxy, m, prefs = evaluate([3, 3, 2, 2, 2], edges)
    assert (actual, proxy, m, prefs) == (
        [4, 6],
        [6, 6],
        28,
        [(0, 18), (Fraction(9), 0)],
    )
    assert min(actual) * 25 < 12**2 < min(proxy) * 25
    a, p, m, f = evaluate([8, 1, 1, 1, 1], edges)
    assert m == 19 and 2486 * 12**2 < 20000 * m < 3197 * 12**2
    assert f[0][0] == 0 < f[0][1] and f[1][1] == 0 < f[1][0]
    return a, p


def middle_example():
    # In each private pentagon u is a duplicate of type 0, and v of type 2.
    weights = [75, 75]
    edges = []
    for _ in range(4):
        start = len(weights)
        weights += [2, 18, 2, 20, 20]
        edges.extend(tuple(sorted((start + j, start + (j + 1) % 5))) for j in range(5))
        edges.extend([(0, start + 1), (0, start + 4), (1, start + 1), (1, start + 3)])
    end = len(weights)
    weights.append(8)
    edges.extend([(0, end), (1, end)])
    return weights, edges


def exhaustive(weights, edges):
    # Gray enumeration up to complement with integer updates on incident edges.
    n = len(weights)
    adj = [[] for _ in weights]
    best = sum(weights[u] * weights[v] for u, v in edges)
    for u, v in edges:
        w = weights[u] * weights[v]
        adj[u].append((v, w))
        adj[v].append((u, w))
    mask = 0
    cost = best
    for k in range(1, 1 << (n - 1)):
        bit = k & -k
        v = bit.bit_length() - 1
        for u, w in adj[v]:
            cost += w if ((mask >> u ^ mask >> v) & 1) else -w
        mask ^= bit
        best = min(best, cost)
    return best


def main(full):
    check_pentagons()
    w, edges = middle_example()
    actual, proxy, m, prefs = evaluate(w, edges)
    W = sum(w)
    assert (len(w), W, m, actual) == (23, 406, 26208, [1600, 6144])
    assert prefs[:4] == [(Fraction(6541824, 961), Fraction(5946624, 961))] * 4
    assert prefs[4] == (0, 19200)
    assert proxy == [Fraction(204432, 31)] * 2
    assert min(proxy) - Fraction(W**2, 25) == Fraction(884, 775)
    density = Fraction(2 * m, W**2)
    assert (
        Fraction(1243, 5000) < density == Fraction(1872, 5887) < Fraction(3197, 10000)
    )
    if full:
        assert exhaustive(w, edges) == min(actual)
    print("Five-cycle: both shared-parity estimates 6; true minimum 4; target 144/25.")
    print(
        f"Middle-band template: {len(w)} vertices, mass {W}, {m} edges, ordered density {density}."
    )
    print(
        f"Actual conditional optima {actual}; shared-parity estimates {proxy[0]} and {proxy[1]}; excess 884/775."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--exhaustive",
        action="store_true",
        help="Additionally visit all 2^22 class cuts.",
    )
    main(parser.parse_args().exhaustive)
