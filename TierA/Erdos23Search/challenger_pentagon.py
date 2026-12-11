"""Test Clebsch labels determined by the neighbourhood of a fixed pentagon."""

import argparse
import itertools
import json
from pathlib import Path

ROOTS = (0, 1, 5, 10, 2)
GENERATORS = (1, 2, 4, 8, 15)


def neighbours(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def signature(adjacent):
    return sum(1 << i for i, active in enumerate(adjacent) if active)


LABELS = {}
for vertex in range(16):
    key = signature((vertex ^ root) in GENERATORS for root in ROOTS)
    LABELS.setdefault(key, []).append(vertex)
DOUBLE = [key for key in LABELS if len(LABELS[key]) == 2]
assert len(DOUBLE) == 5


def penalty(x, y):
    return 0 if (x ^ y) in GENERATORS else 2 if x != y else 4


def pentagons(graph):
    for a in range(len(graph)):
        for b in neighbours(graph[a] >> (a + 1)):
            b += a + 1
            for d in neighbours(graph[a] >> (b + 1)):
                d += b + 1
                for c in neighbours(graph[b]):
                    if c <= a or c == d:
                        continue
                    for e in neighbours(graph[c] & graph[d]):
                        if e > a and e != b:
                            yield (a, b, c, e, d)


def optimize_labels(edges, allowed, best, stop_at):
    unavoidable = [
        min(penalty(i, j) for i in allowed[u] for j in allowed[v]) for u, v in edges
    ]
    base = len(edges) + sum(unavoidable)
    if base >= best:
        return best
    adj = [[] for _ in allowed]
    for (u, v), low in zip(edges, unavoidable):
        adj[u].append((v, low))
        adj[v].append((u, low))
    labels = [None if len(xs) > 1 else xs[0] for xs in allowed]
    order = sorted(
        (i for i, x in enumerate(labels) if x is None),
        key=lambda i: -len(adj[i]),
    )

    def visit(k, cost):
        nonlocal best
        if cost >= best or (stop_at is not None and best <= stop_at):
            return
        if k == len(order):
            best = cost
            return
        u = order[k]
        for x in allowed[u]:
            labels[u] = x
            visit(
                k + 1,
                cost
                + sum(
                    penalty(x, labels[v]) - low
                    for v, low in adj[u]
                    if labels[v] is not None
                ),
            )
        labels[u] = None

    visit(0, base)
    return best


def solve(graph, cycles=None, split=False, relax=False, stop_at=None, fix_roots=False):
    edges = [(v, u) for v, mask in enumerate(graph) for u in neighbours(mask) if v < u]
    m = len(edges)
    best = 5 * m
    # The labels assigned to different classes can be reused for every pentagon.
    common_labels = [
        {
            key: vals[bits[DOUBLE.index(key)]] if key in DOUBLE else vals[0]
            for key, vals in LABELS.items()
        }
        for bits in itertools.product(range(2), repeat=5)
    ]
    num = 0
    for roots in pentagons(graph) if cycles is None else cycles:
        if stop_at is not None and best <= stop_at:
            break
        num += 1
        classes = [signature((mask >> r) & 1 for r in roots) for mask in graph]
        if not split:
            pairs = {}
            for u, v in edges:
                k = tuple(sorted((classes[u], classes[v])))
                pairs[k] = pairs.get(k, 0) + 1
            cost = min(
                m
                + sum(w * penalty(labels[a], labels[b]) for (a, b), w in pairs.items())
                for labels in common_labels
            )
            best = min(cost, best)
        else:
            # Certain thresholds can be rejected by only the unavoidable cost,
            # before a single ambiguous vertex is assigned.
            allowed = [
                [v for key, vs in LABELS.items() if key & t == t for v in vs]
                if relax
                else LABELS[t]
                for t in classes
            ]
            if fix_roots:
                for index, vertex in enumerate(roots):
                    allowed[vertex] = [ROOTS[index]]
            best = optimize_labels(edges, allowed, best, stop_at)
    return num, best if num else None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("--split", action="store_true")
    parser.add_argument("--limit", type=int, default=25)
    args = parser.parse_args()
    for rec in json.loads(args.catalogue.read_text()):
        n, graph = rec["n"], rec["adj"]
        m = sum(x.bit_count() for x in graph) // 2
        if (
            n > args.limit
            or not 1243 * n * n < 10000 * m
            or not 20000 * m < 3197 * n * n
        ):
            continue
        cycles, cost = solve(graph, split=args.split)
        verdict = (
            "no pentagon" if cost is None else "FAIL" if 5 * cost > n * n else "pass"
        )
        print(rec["name"], n, m, m - rec["maxcut"], cycles, cost, verdict, flush=True)
