"""Minimize a single Clebsch character over exact pentagon profiles by integral s-t flow."""

import argparse
from collections import Counter, deque
from pathlib import Path

from defender_pentagon import BASE, ROOTS, TWINS, penalty, pentagons

MASKS = (14, 13, 11, 7, 15)
SIGNATURES = {
    sum((penalty(label, r) == 0) << i for i, r in enumerate(ROOTS)): j
    for j, label in enumerate(BASE)
}
COLOURS = {}
for mask in MASKS:
    base_colours = tuple((x & mask).bit_count() % 2 for x in BASE)
    free_classes = [
        i for i, t in enumerate(TWINS) if (t & mask).bit_count() % 2 != base_colours[i]
    ]
    a, b = free_classes
    assert (a - b) % 5 in (1, 4)
    COLOURS[mask] = base_colours, a, b


def mincut(caps, s, t):
    flow = 0
    while True:
        parent = {s: None}
        q = deque([s])
        while q and t not in parent:
            u = q.popleft()
            for v, k in caps[u].items():
                if k and v not in parent:
                    parent[v] = u
                    q.append(v)
        if t not in parent:
            return flow, parent.keys()
        v = t
        path = []
        while v != s:
            u = parent[v]
            path.append((u, v))
            v = u
        val = min(caps[u][v] for u, v in path)
        flow += val
        for u, v in path:
            caps[u][v] -= val
            caps[v][u] += val


def best_character(graph, edge_list, roots, types, mask, weights=None, pin_roots=True):
    colours, a, b = COLOURS[mask]
    # For a true rooted labeling the five roots themselves stay fixed.
    free = {
        u
        for u, j in enumerate(types)
        if j in (a, b) and (not pin_roots or u not in roots)
    }
    s, t = len(graph), len(graph) + 1
    caps = [Counter() for _ in range(t + 1)]
    fixed_loss = 0
    for u, v in edge_list:
        w = 1 if weights is None else weights[u] * weights[v]
        if v in free and u not in free:
            u, v = v, u
        if u not in free:
            fixed_loss += w * (colours[types[u]] == colours[types[v]])
        elif v not in free:
            # Source side corresponds to transformed colour 0. Endpoints in
            # class b have their colour complemented to turn equalities into cuts.
            forbidden = colours[types[v]] ^ (types[u] == b)
            if forbidden:
                caps[s][u] += w
            else:
                caps[u][t] += w
        else:
            assert types[u] != types[v]
            caps[u][v] += w
            caps[v][u] += w
    value, source_side = mincut(caps, s, t)
    cut = [
        ((u not in source_side) ^ (types[u] == b)) if u in free else colours[types[u]]
        for u in range(len(graph))
    ]
    assert fixed_loss + value == sum(
        (cut[x] == cut[y]) * (1 if weights is None else weights[x] * weights[y])
        for x, y in edge_list
    )
    return fixed_loss + value, cut


def best_pentagon(graph, transitive, stop_on_success):
    edge_list = [(u, v) for u, ns in enumerate(graph) for v in ns if v > u]
    n = len(graph)
    assert all(
        bool(graph[u] & graph[v]) == (v not in graph[u])
        for u in range(n)
        for v in range(u)
    )
    best = len(edge_list)
    tested = 0
    for roots in pentagons(graph):
        if transitive and roots[0] != 0:
            break
        sig = [
            SIGNATURES[sum((x in ns) << i for i, x in enumerate(roots))] for ns in graph
        ]
        tested += 1
        for mask in MASKS:
            loss, _ = best_character(graph, edge_list, roots, sig, mask)
            best = min(best, loss)
            if stop_on_success and 25 * best <= n * n:
                return tested, best
    return tested, best


def graph_from_dihedral(r, a, b):
    graph = [set() for _ in range(2 * r)]
    for i in range(r):
        for j in range(r):
            k = (i + j) % r
            if a >> j & 1:
                graph[i].add(k)
                graph[r + i].add(r + k)
            if b >> j & 1:
                graph[i].add(r + k)
                graph[r + k].add(i)
    return graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dihedral_list", type=Path)
    args = parser.parse_args()
    seen = Counter()
    for line in args.dihedral_list.read_text().splitlines():
        if not line.startswith("graph "):
            continue
        r, a, b, opt, _ = map(int, line.split()[1:])
        g = graph_from_dihedral(r, a, b)
        tried, loss = best_pentagon(g, transitive=True, stop_on_success=True)
        assert not tried or opt <= loss
        status = (
            "no-pentagon"
            if not tried
            else "pass"
            if 25 * loss <= len(g) ** 2
            else "obstruction"
        )
        seen[status] += 1
        if status == "obstruction":
            print(
                f"{status}: D_{r}, A={a}, B={b}, roots={tried}, optimum={opt}, rooted={loss}",
                flush=True,
            )
    print(f"Dihedral representatives {dict(seen)}")


if __name__ == "__main__":
    main()
