"""Replay optimal fractional cut covers and solve weighted three-class profiles exactly."""

import json
from collections import deque
from fractions import Fraction
from math import lcm
from pathlib import Path


def template(k):
    """List every edge with its orbit under anchor permutations and shore swap."""
    masks = range(1 << k)
    edges = []
    orbits = [('anchor', s, 0) for s in range(1, k + 1)]
    orbits += [('cross', s, t) for s in range(k + 1) for t in range(s, k + 1 - s)]
    for i in range(k):
        for x in masks:
            if x & (1 << i):
                for side in range(2):
                    edges.append((i, k + side * len(masks) + x,
                                  orbits.index(('anchor', x.bit_count(), 0))))
    for x in masks:
        for y in masks:
            if not x & y:
                sizes = sorted((x.bit_count(), y.bit_count()))
                edges.append((k + x, k + len(masks) + y, orbits.index(('cross', *sizes))))
    return edges


def minimum_cut(capacity, source, sink):
    """Find a minimum directed cut with exact nonnegative integer capacities."""
    residual = [row.copy() for row in capacity]
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, amount in enumerate(residual[u]):
                if amount and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return set(parent)
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        gain = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= gain
            residual[v][u] += gain


def best_cut(k, weighted_edges):
    """Fix the anchor bits, flip the right shore, and minimize by a terminal cut."""
    width = 1 << k
    order = k + 2 * width
    source, sink = order, order + 1
    best = None
    # Global cut complementation lets us fix the last anchor to zero.
    for anchor_bits in range(1 << (k - 1)):
        caps = [[0] * (order + 2) for _ in range(order + 2)]
        for u, v, weight in weighted_edges:
            if u < k:
                # Terminal arcs charge equality of the original colors.
                unwanted = ((anchor_bits >> u) & 1) ^ int(v >= k + width)
                if unwanted == 0:
                    caps[v][sink] += weight
                else:
                    caps[source][v] += weight
            else:
                caps[u][v] += weight
                caps[v][u] += weight
        left = minimum_cut(caps, source, sink)
        mask = anchor_bits
        for v in range(k, order):
            mask |= ((v not in left) ^ (v >= k + width)) << v
        loss = sum(w for u, v, w in weighted_edges if ((mask >> u) ^ (mask >> v)) & 1 == 0)
        network_value = sum(caps[u][v] for u in left for v in range(order + 2) if v not in left)
        assert loss == network_value
        if best is None or loss < best[0]:
            best = loss, mask
    return best


def replay():
    data = json.loads(Path(__file__).with_suffix('.json').read_text())
    for case in data:
        k, target = case['k'], Fraction(case['bound'])
        edges = template(k)
        cuts = case['cuts']
        assert all(0 <= mask < 1 << (k + 2 * (1 << k)) and w > 0 for mask, w in cuts)
        total = sum(w for _, w in cuts)
        worst = max(sum(w for mask, w in cuts if ((mask >> u) ^ (mask >> v)) & 1 == 0)
                    for u, v, _ in edges)
        assert Fraction(worst, total) == target
        orbit_weight = list(map(Fraction, case['dual']))
        scale = lcm(*(v.denominator for v in orbit_weight))
        weighted_edges = [(u, v, int(scale * orbit_weight[i])) for u, v, i in edges]
        assert all(w >= 0 for _, _, w in weighted_edges)
        assert sum(w for _, _, w in weighted_edges) == scale
        minimum, mask = best_cut(k, weighted_edges)
        assert Fraction(minimum, scale) == target
        if k == 2:
            # Independent brute-force control of the terminal reduction.
            brute = min(sum(w for u, v, w in weighted_edges if (m >> u ^ m >> v) & 1 == 0)
                        for m in range(1 << (k + 2 * (1 << k) - 1)))
            assert minimum == brute
        print(f'{k} blocks, {k + 2 * (1 << k)} vertices, {len(edges)} edges, '
              f'{len(cuts)} cuts, exact optimal loss fraction {target}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    replay()
