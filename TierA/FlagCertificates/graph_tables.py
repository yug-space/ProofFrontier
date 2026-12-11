"""Enumerate rooted edge and joint flag counts on the 7-vertex triangle-free atlas."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import lcm, perm

import networkx as nx
import numpy as np
from numba import njit


@cache
def atlas():
    graphs = [g for g in nx.graph_atlas_g() if not any(nx.triangles(g).values())]
    # Check completeness by one-vertex extension and by explicit isomorphism.
    for n in range(7):
        extensions = {}
        for h in (g for g in graphs if len(g) == n + 1):
            degrees = tuple(sorted(k for _, k in h.degree))
            extensions.setdefault(degrees, []).append(h)
        for g in (g for g in graphs if len(g) == n):
            for mask in range(1 << n):
                if any(mask >> u & mask >> v & 1 for u, v in g.edges):
                    continue
                h = g.copy()
                h.add_node(n)
                h.add_edges_from((u, n) for u in range(n) if mask >> u & 1)
                degrees = tuple(sorted(k for _, k in h.degree))
                assert any(nx.is_isomorphic(h, candidate) for candidate in extensions[degrees])
    return graphs


def code(g, order):
    return sum(1 << k for k, (u, v) in enumerate(combinations(order, 2)) if g.has_edge(u, v))


def roots(r):
    codes = sorted({min(code(g, p) for p in permutations(range(r))) for g in atlas() if len(g) == r})
    label = np.full(1 << (r * (r - 1) // 2), -1, dtype=np.int64)
    for index, x in enumerate(codes):
        label[x] = index
    orders = [p + tuple(v for v in range(7) if v not in p) for p in permutations(range(7), r)]
    return codes, label, np.asarray(orders, dtype=np.int64)


def adjacency():
    return np.array([nx.to_numpy_array(g, dtype=np.int64) for g in atlas() if len(g) == 7])


@njit
def root_type(matrix, order, r, labels):
    code = 0
    bit = 0
    for a in range(r):
        for b in range(a + 1, r):
            code += matrix[order[a], order[b]] << bit
            bit += 1
    return labels[code]


@njit
def edge_counts(graphs, r, labels, orders, types):
    categories = r + (1 << r)
    weights = np.zeros((types, categories, categories, len(graphs)), dtype=np.int64)
    roots = np.zeros((types, len(graphs)), dtype=np.int64)
    for index, graph in enumerate(graphs):
        for order in orders:
            t = root_type(graph, order, r, labels)
            if t < 0:
                continue
            roots[t, index] += 1
            ids = np.arange(7)
            for v in range(r, 7):
                ids[v] = r + sum_bits(graph, order, v, r)
            for u in range(7):
                for v in range(u + 1, 7):
                    if graph[order[u], order[v]] == 0:
                        continue
                    a, b = min(ids[u], ids[v]), max(ids[u], ids[v])
                    if v < r:
                        factor = 60
                    elif u < r:
                        factor = 60 * (25-r) // (7-r)
                    else:
                        factor = 60 * (25-r) * (24-r) // ((7-r) * (6-r))
                    weights[t, a, b, index] += factor
    return roots, weights


@njit
def sum_bits(graph, order, v, r):
    mask = 0
    for a in range(r):
        mask += graph[order[v], order[a]] << a
    return mask


def edge_tables():
    edges = {}
    graphs = adjacency()
    for r in range(1, 6):
        codes, labels, orders = roots(r)
        vs, ws = edge_counts(graphs, r, labels, orders, len(codes))
        for t, code in enumerate(codes):
            i, j = np.nonzero(np.any(ws[t], axis=2))
            categories = sorted(set(i) | set(j))
            root_edges = [pair for bit, pair in enumerate(combinations(range(r), 2))
                          if code & (1 << bit)]
            # This is the category map used by FlagEdgeRows.categories in Lean.
            expected = list(range(r)) + [
                r + mask for mask in range(1 << r)
                if all(not (mask & (1 << a) and mask & (1 << b)) for a, b in root_edges)
            ]
            assert categories == expected, (r, code)
            compressed = {v: k for k, v in enumerate(categories)}
            edges[r, code] = (np.array([compressed[a] for a in i]),
                              np.array([compressed[b] for b in j]),
                              ws[t, i, j], vs[t])
    return edges


def feature_ids(r, s):
    edges = [(i, j) for i, j in combinations(range(r+s), 2) if j >= r]
    lookup = {p: i for i, p in enumerate(edges)}
    renamings = []
    for p in permutations(range(r, r+s)):
        order = (*range(r), *p)
        renamings.append([lookup[tuple(sorted((order[i], order[j])))] for i, j in edges])
    names = []
    for flag in range(1 << len(edges)):
        names.append(min(sum(((flag >> j) & 1) << i for i, j in enumerate(renaming))
                         for renaming in renamings))
    indexes = {v: i for i, v in enumerate(sorted(set(names)))}
    return np.array([indexes[v] for v in names])


@njit
def joint_counts(graphs, r, s, labels, orders, extensions, factors, features, types):
    size = np.max(features) + 1
    result = np.zeros((types, len(graphs), size, size), dtype=np.int64)
    for index, graph in enumerate(graphs):
        for order in orders:
            t = root_type(graph, order, r, labels)
            if t < 0:
                continue
            ids = np.zeros(len(extensions), dtype=np.int64)
            for i, ext in enumerate(extensions):
                flag = 0
                bit = 0
                for a in range(r):
                    for b in range(s):
                        flag += graph[order[a], order[r+ext[b]]] << bit
                        bit += 1
                for a in range(s):
                    for b in range(a + 1, s):
                        flag += graph[order[r+ext[a]], order[r+ext[b]]] << bit
                        bit += 1
                ids[i] = features[flag]
            for i in range(len(ids)):
                for j in range(len(ids)):
                    result[t, index, ids[i], ids[j]] += factors[i, j]
    return result


def moment_tables():
    graphs = adjacency()
    moments = {}
    for r in range(6):
        codes, labels, orders = roots(r)
        for s in range(1, (7-r)//2 + 1):
            extensions = list(combinations(range(7-r), s))
            weights = {k: Fraction(perm(25-r, k), perm(7-r, k)) for k in range(s, 2*s+1)}
            common = lcm(*(f.denominator for f in weights.values()))
            factors = np.array([[int(common * weights[len(set(a) | set(b))]) for a in extensions]
                                for b in extensions])
            # A single cell is bounded by the sum of every possible contribution.
            assert len(orders) * len(extensions)**2 * int(factors.max()) < 2**63
            matrices = joint_counts(graphs, r, s, labels, orders, np.array(extensions),
                                    factors, feature_ids(r, s), len(codes))
            for t, code in enumerate(codes):
                block = matrices[t]
                keep = np.any(block, axis=(0, 1))
                moments[r, s, code] = block[:, keep, :][:, :, keep]
    return moments
