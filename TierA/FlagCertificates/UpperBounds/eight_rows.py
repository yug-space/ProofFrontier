"""Exact six-root estimators on every unlabeled triangle-free eight-vertex graph."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations

import networkx as nx
import numpy as np
from scipy.sparse import coo_matrix

from graph_tables import atlas


def adjacency(graph):
    return tuple(sum(1 << u for u in graph[v]) for v in range(len(graph)))


def degree_signature(graph):
    return tuple(sorted(d for _, d in graph.degree()))


def graph_extensions(parents):
    buckets = defaultdict(list)
    for graph in parents:
        g = adjacency(graph)
        for mask in range(1 << len(graph)):
            if any(mask >> i & 1 and mask & neighbors for i, neighbors in enumerate(g)):
                continue
            h = graph.copy()
            h.add_node(len(g))
            h.add_edges_from((len(g), i) for i in range(len(g)) if mask >> i & 1)
            bucket = buckets[degree_signature(h)]
            if not any(nx.is_isomorphic(h, candidate) for candidate in bucket):
                bucket.append(h)
    return [g for bucket in buckets.values() for g in bucket]


def induced_mask(g, order):
    return sum(((g[v] >> order[i]) & 1) << (j*(j-1)//2 + i)
               for j, v in enumerate(order) for i in range(j))


ORDERS = tuple(permutations(range(6)))
PAIRS = [(i, j) for j in range(6) for i in range(j)]
BIT_PERMS = np.array([[PAIRS.index(tuple(sorted((p[i], p[j])))) for i, j in PAIRS]
                      for p in ORDERS])
POWERS = 1 << np.arange(15)


@cache
def canonical(raw):
    values = ((raw >> BIT_PERMS) & 1) @ POWERS
    least = int(values.min())
    return least, tuple(ORDERS[i] for i in np.flatnonzero(values == least))


def build_eight_tables():
    six = [g for g in atlas() if len(g) == 6]
    seven = [g for g in atlas() if len(g) == 7]
    eight = graph_extensions(seven)
    assert len(eight) == 410 and len(seven) == 107
    six_codes = [canonical(induced_mask(adjacency(g), range(6)))[0] for g in six]
    seven_by_degrees = defaultdict(list)
    for j, g in enumerate(seven):
        seven_by_degrees[degree_signature(g)].append((j, g))
    deletion = np.zeros((len(seven), len(eight)), dtype=np.int64)
    profiles = defaultdict(list)
    for col, h in enumerate(eight):
        g = adjacency(h)
        for u in range(8):
            child = h.subgraph(v for v in range(8) if v != u)
            matches = [j for j, candidate in seven_by_degrees[degree_signature(child)]
                       if nx.is_isomorphic(child, candidate)]
            assert len(matches) == 1
            deletion[matches[0], col] += 1
        counts = Counter()
        for a, b in combinations(range(8), 2):
            roots = tuple(v for v in range(8) if v not in (a, b))
            code, orders = canonical(induced_mask(g, roots))
            edge = (g[a] >> b) & 1
            for order in orders:
                ai = sum(((g[a] >> roots[u]) & 1) << j for j, u in enumerate(order))
                bi = sum(((g[b] >> roots[u]) & 1) << j for j, u in enumerate(order))
                counts[code, min(ai, bi), max(ai, bi), edge] += 1
        for (code, a, b, edge), count in counts.items():
            profiles[code].append(((a, b, edge), col, count))
    assert np.all(deletion.sum(axis=0) == 8)
    tables = {}
    for code, entries in profiles.items():
        keys = sorted({key for key, _, _ in entries})
        indexes = {key: j for j, key in enumerate(keys)}
        counts = coo_matrix(([n for _, _, n in entries],
                            ([indexes[key] for key, _, _ in entries], [j for _, j, _ in entries])),
                           shape=(len(keys), len(eight))).tocsr()
        root_edges = [(i, j) for bit, (i, j) in enumerate(PAIRS) if code >> bit & 1]
        masks = [m for m in range(64) if all(not(m >> i & m >> j & 1) for i, j in root_edges)]
        indices = {m: j for j, m in enumerate(masks)}
        first, second, edges = np.asarray(keys).T
        tables[code] = (root_edges, masks, np.array([indices[m] for m in first]),
                        np.array([indices[m] for m in second]), edges, counts)
    return deletion, six_codes, tables, np.array([nx.to_numpy_array(g, dtype=np.int64) for g in eight])


def rooted_row(tables, six_codes, kind, key, args, m, loss, q):
    code = six_codes[key] if kind == 'edge8' else key
    root_edges, masks, i, j, edges, counts = tables[code]
    if kind == 'edge8':
        sizes = np.array([a.bit_count() for a in masks])
        values = 2*(len(root_edges) - m) + 19*(sizes[i] + sizes[j]) + 342*edges
    elif kind == 'square8':
        weights, z = args
        assert len(weights) == len(masks) and all(type(v) is int for v in weights) and type(z) is int
        a, b = np.asarray(weights)[i], np.asarray(weights)[j]
        values = -(684*a*b + 19*(a*a + b*b) - (2*z+1)*19*(a+b) + 2*z*(z+1))
    elif kind == 'cut8':
        signs, = args
        assert len(signs) == 6 + len(masks) and all(type(s) is int and s in (-1, 0, 1) for s in signs)

        def cost(a, b):
            return (2*q.numerator if signs[a] == signs[b] == 0
                    else q.denominator*(1 + signs[a]*signs[b]))

        at_roots = sum(2*cost(a, b) for a, b in root_edges)
        one = np.array([sum(19*cost(u, 6+c) for u in range(6) if mask >> u & 1)
                        for c, mask in enumerate(masks)])
        pair = np.array([cost(6+a, 6+b) for a, b in zip(i, j)])
        values = 4*q.denominator*loss - at_roots - one[i] - one[j] - 342*edges*pair
    else:
        raise ValueError(kind)
    return tuple(map(int, values @ counts))


def external_flag_moment(graphs8, key):
    from fractions import Fraction
    from math import lcm, perm
    from graph_tables import feature_ids, joint_counts

    r, s, code = key
    assert (r, s) in ((0, 4), (2, 3), (4, 2))
    root_pairs = list(combinations(range(r), 2))
    root_edges = [pair for j, pair in enumerate(root_pairs) if (code >> j) & 1]
    variable = [(i, j) for i, j in combinations(range(r+s), 2) if j >= r]
    original = feature_ids(r, s)
    valid = []
    for raw in range(len(original)):
        edges = set(root_edges) | {e for i, e in enumerate(variable) if raw >> i & 1}
        if not any((i,j) in edges and (i,k) in edges and (j,k) in edges
                   for i,j,k in combinations(range(r+s), 3)):
            valid.append(raw)
    ids = {v: j for j, v in enumerate(sorted({original[raw] for raw in valid}))}
    features = np.zeros_like(original)
    for raw in valid:
        features[raw] = ids[original[raw]]
    orders = np.array([p + tuple(i for i in range(8) if i not in p)
                       for p in permutations(range(8), r)])
    ext = list(combinations(range(8-r), s))
    weights = {k: Fraction(perm(25-r, k), perm(8-r, k)) for k in range(s, 2*s+1)}
    den = lcm(*(x.denominator for x in weights.values()))
    factors = np.array([[int(den*weights[len(set(a) | set(b))]) for a in ext] for b in ext])
    assert len(orders)*len(ext)**2*int(factors.max()) < 2**63
    labels = np.full(1 << len(root_pairs), -1, dtype=np.int64)
    labels[code] = 0
    mat = joint_counts(graphs8, r, s, labels, orders, np.array(ext), factors, features, 1)[0]
    i, j = np.triu_indices(len(ids))
    counts = mat[:,i,j].T
    keep = np.any(counts, axis=1)
    # A symmetric off-diagonal pair contributes to both ordered products.
    i, j = i[keep], j[keep]
    return i, j, coo_matrix(counts[keep]*(1 + (i != j).astype(int))[:,None]).tocsr()


def moment_row(block, kind, key, args):
    from math import comb
    i, j, counts = block
    vector = args[0]
    assert len(vector) == max(max(i), max(j))+1 and all(type(v) is int for v in vector)
    v = np.asarray(vector, dtype=object)
    factors = -v[i]*v[j]
    if kind == 'consecutive8':
        full, z = comb(25-key[0], key[1]), args[1]
        assert type(z) is int
        factors = 2*full**2*factors + (2*z+1)*full*(v[i]+v[j]) - 2*z*(z+1)
    if max(map(abs, factors))*int(counts.sum(axis=0).max()) < 2**63:
        return tuple(map(int, np.asarray(factors, dtype=np.int64) @ counts))
    # Object arithmetic preserves exactness even for a large integer witness.
    result = [0]*counts.shape[1]
    for n, multiplier in enumerate(factors):
        if multiplier:
            start, end = counts.indptr[n:n+2]
            for col, value in zip(counts.indices[start:end], counts.data[start:end]):
                result[col] += int(multiplier)*int(value)
    return tuple(result)
