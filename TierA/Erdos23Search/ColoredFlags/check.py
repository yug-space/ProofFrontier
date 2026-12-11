"""Check the finite optimal-cut inequalities with Python integers only."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
import gzip
import json
from pathlib import Path


def encoded(graph, order):
    """Column-major upper-triangle bit mask in the indicated vertex order."""
    return sum(
        ((graph[v] >> order[i]) & 1) << (j * (j - 1) // 2 + i)
        for j, v in enumerate(order) for i in range(j)
    )


@cache
def adjacency(n, mask):
    result = [0] * n
    for j in range(n):
        for i in range(j):
            if mask >> (j * (j - 1) // 2 + i) & 1:
                result[i] |= 1 << j
                result[j] |= 1 << i
    return tuple(result)


def relabel(bits, order):
    return sum(((bits >> v) & 1) << i for i, v in enumerate(order))


@cache
def canonical(n, edges, colors):
    graph = adjacency(n, edges)
    reds = [i for i in range(n) if colors >> i & 1]
    blues = [i for i in range(n) if not (colors >> i & 1)]
    orders = [a + b for a in permutations(reds) for b in permutations(blues)]
    values = [encoded(graph, order) for order in orders]
    least = min(values)
    return (len(reds), least), [order for order, value in zip(orders, values) if value == least]


def colored_states():
    """Add one vertex in both colors, using every independent neighborhood."""
    states = {(0, 0)}
    for n in range(6):
        extended = set()
        for red, edges in states:
            graph = adjacency(n, edges)
            for neighbors in range(1 << n):
                if any(neighbors >> v & 1 and neighbors & graph[v] for v in range(n)):
                    continue
                new_edges = edges | (neighbors << (n * (n - 1) // 2))
                for color in (0, 1):
                    colors = ((1 << red) - 1) | (color << n)
                    extended.add(canonical(n + 1, new_edges, colors)[0])
        states = extended
    return sorted(states)


@cache
def marked(n, edges, colors, subset):
    key, orders = canonical(n, edges, colors)
    return key, min(relabel(subset, p) for p in orders)


@cache
def category_indices(r, edges):
    g = adjacency(r, edges)
    masks = [
        mask for mask in range(1 << r)
        if all(not (mask >> u & 1 and (g[u] & mask)) for u in range(r))
    ]
    categories = list(range(r)) + [r + 2 * mask + color for mask in masks for color in (0, 1)]
    return {cat: j for j, cat in enumerate(categories)}


def coefficients(state, policies, moments):
    red, edges = state
    g = adjacency(6, edges)
    color = (1 << red) - 1
    old = [(color >> i) & 1 for i in range(6)]
    pairs = [(u, v) for u, v in combinations(range(6), 2) if g[u] >> v & 1]
    values = Counter()
    for size in range(1, 6):
        for roots in combinations(range(6), size):
            others = tuple(i for i in range(6) if i not in roots)
            e, c = encoded(g, roots), relabel(color, roots)
            root, orders = canonical(size, e, c)
            if size == 5:
                z, = others
                values["n5", root] += 1
                values["red5", root] += c.bit_count() + 20 * old[z]
                for i, u in enumerate(roots):
                    row = marked(5, e, c, 1 << i)
                    degree = g[u].bit_count() + 19 * (g[u] >> z & 1)
                    values["degree", row] += degree - 11
                    for j, v in enumerate(roots[:i]):
                        if g[u] >> v & 1:
                            continue
                        common = g[u] & g[v]
                        number = common.bit_count() + 19 * (common >> z & 1)
                        values["saturated", marked(5, e, c, (1 << i) | (1 << j))] += 1 - number
                for mark in range(1, 32):
                    subset = sum(1 << v for j, v in enumerate(roots) if mark >> j & 1)
                    change = 0
                    for u, v in pairs:
                        if ((subset >> u) ^ (subset >> v)) & 1:
                            weight = 20 if z in (u, v) else 1
                            change += weight if old[u] == old[v] else -weight
                    values["flip", marked(5, e, c, mark)] += change
                continue
            # A two-endpoint estimator for each fixed root set.
            root_set = set(roots)
            weighted = []
            for u, v in pairs:
                outside = (u not in root_set) + (v not in root_set)
                # Sixty clears every denominator in these sampling factors.
                weight = (60, 60*(25-size)//(6-size),
                          60*(25-size)*(24-size)//((6-size)*(5-size)))[outside]
                weighted.append((u, v, weight))
            if size == 4:
                values["n4", root] += 1
                for u, v, weight in weighted:
                    values["edges4", root, old[u] + old[v]] += weight // 30
                for i, u in enumerate(roots):
                    touched = sum(w//30 for a, b, w in weighted if g[u] & ((1 << a) | (1 << b)))
                    values["neighborhood", marked(4, e, c, 1 << i)] += touched - 138
                    for j, v in enumerate(roots[:i]):
                        if not (g[u] >> v & 1):
                            continue
                        union = g[u] | g[v]
                        internal = sum(w//30 for a, b, w in weighted if union >> a & union >> b & 1)
                        key = marked(4, e, c, (1 << i) | (1 << j))
                        values["edgeUnion", key] += internal - 86
            if size == 4 and root in moments:
                for order in orders:
                    labels = tuple(roots[j] for j in order)
                    cells = [2 * relabel(g[i], labels) + old[i] for i in others]
                    for key, coefficients_by_cell in moments[root]:
                        a, b = (coefficients_by_cell.get(c, 0) for c in cells)
                        j = key[3]
                        twice_mean = 21 * (a + b)
                        twice_square = 21 * (a * a + b * b) + 840 * a * b
                        values[key] += -twice_square + (2*j+1)*twice_mean - 2*j*(j+1)
            signature = (size, *root)
            maps = policies.get(signature)
            if not maps:
                continue
            indices = category_indices(size, root[1])
            for order in orders:
                labels = [roots[j] for j in order]
                cats = [0] * 6
                for i in others:
                    cats[i] = indices[size + 2 * relabel(g[i], labels) + old[i]]
                for j, v in enumerate(labels):
                    cats[v] = j
                for signs in maps:
                    change = sum(w * (int(old[u] == old[v]) - int(signs[cats[u]] == signs[cats[v]]))
                                 for u, v, w in weighted)
                    values["recolor", signature, signs] += change
    return values


def tupleify(x):
    return tuple(map(tupleify, x)) if isinstance(x, list) else x


def verify():
    with gzip.open(Path(__file__).with_name("duals.json.gz"), "rt") as handle:
        certs = json.load(handle)
    states = colored_states()
    assert len(states) == 1031
    policies = defaultdict(set)
    moments = defaultdict(dict)
    inequality = {"integerMoment", "flip", "degree", "saturated", "neighborhood", "edgeUnion", "recolor"}
    equality = {"edgeCount", "monoCount", "redCount", "redEdgeCount"}
    branches = set()
    for cert in certs:
        branch = (cert["red"], cert["red_internal"])
        assert branch not in branches
        branches.add(branch)
        cert["terms"] = [(tupleify(key), w) for key, w in cert["terms"]]
        for key, weight in cert["terms"]:
            assert type(weight) is int and (key[0] in equality or key[0] in inequality and weight >= 0)
            if key[0] == "integerMoment":
                _, root, terms, j = key
                assert type(j) is int and all(type(c) is int and type(v) is int for c, v in terms)
                moments[root][key] = dict(terms)
            if key[0] == "recolor":
                _, root, signs = key
                assert len(signs) == len(category_indices(root[0], root[2]))
                assert all(s in (-1, 1) for s in signs)
                policies[root].add(signs)
    assert branches == {(7, t) for t in range(5)} | {(8, t) for t in range(4, 10)}
    moments = {root: tuple(entries.items()) for root, entries in moments.items()}
    minima = [None] * len(certs)
    for state in states:
        rows = coefficients(state, policies, moments)
        for j, cert in enumerate(certs):
            total = 0
            for key, w in cert["terms"]:
                kind, root = key[:2]
                if kind == "redCount":
                    v = rows["red5", root] - cert["red"] * rows["n5", root]
                elif kind in ("monoCount", "edgeCount", "redEdgeCount"):
                    blue, cross, red = (rows["edges4", root, c] for c in range(3))
                    nroot = rows["n4", root]
                    if kind == "monoCount":
                        v = blue + red - 52 * nroot
                    elif kind == "edgeCount":
                        v = blue + cross + red - 190 * nroot
                    else:
                        v = red - 2 * cert["red_internal"] * nroot
                else:
                    v = rows[key]
                total += w * v
            assert total > 0, (state, j)
            minima[j] = total if minima[j] is None else min(minima[j], total)
    for c, minimum in zip(certs, minima):
        assert minimum == c["min_coordinate"]
        print(f"red side {c['red']}, internal edges {c['red_internal']}, "
              f"{len(c['terms'])} terms, all 1,031 coefficients positive")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run the checker with Python assertions enabled.")
    verify()
