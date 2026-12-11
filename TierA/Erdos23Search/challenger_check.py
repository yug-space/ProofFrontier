"""Replay the two dihedral records with independent cut and pentagon checks."""

from challenger_pentagon import GENERATORS, ROOTS, neighbours, penalty, pentagons, solve


def dihedral(r, rotations, reflections):
    # Left multiplication by every group element, written r^i s^j.
    generators = [(s, 0) for s in neighbours(rotations)]
    generators += [(s, 1) for s in neighbours(reflections)]
    graph = []
    for reflection in range(2):
        for i in range(r):
            signs = -1 if reflection else 1
            vertices = [
                ((i + signs * s) % r) + (j ^ reflection) * r for s, j in generators
            ]
            graph.append(sum(1 << v for v in vertices))
    return graph


def is_triangle_free(graph):
    return all(
        not (adj & graph[j]) for i, adj in enumerate(graph) for j in neighbours(adj)
    )


def maximal(graph):
    return all(
        ((adj >> j) & 1) or adj & graph[j]
        for i, adj in enumerate(graph)
        for j in range(i)
    )


def optimal_by_cover(graph, extra=None):
    # Pick a large independent set. Each choice on its complement extends
    # optimally by independently choosing the cheaper side for its vertices.
    extra = extra or [0] * len(graph)
    assert all((duplicate & adj) == duplicate for adj, duplicate in zip(graph, extra))
    independent = []

    def choose(candidates, chosen):
        nonlocal independent
        if len(chosen) > len(independent):
            independent = chosen
        while candidates and len(chosen) + candidates.bit_count() > len(independent):
            k = candidates & -candidates
            v = k.bit_length() - 1
            candidates ^= k
            choose(candidates & ~graph[v], chosen + [v])

    choose((1 << len(graph)) - 1, [])
    cover = [v for v in range(len(graph)) if v not in independent]
    allowed = sum(1 << v for v in cover)
    degree = [
        adj.bit_count() + duplicate.bit_count() for adj, duplicate in zip(graph, extra)
    ]
    internal_degree = [
        (adj & allowed).bit_count() + (duplicate & allowed).bit_count()
        for adj, duplicate in zip(graph, extra)
    ]
    internal_loss = sum(internal_degree[v] for v in cover) // 2
    left = 0
    best = len(graph) ** 2
    for gray in range(1 << (len(cover) - 1)):
        if gray:
            v = cover[(gray & -gray).bit_length() - 1]
            left_neighbours = (graph[v] & left).bit_count() + (
                extra[v] & left
            ).bit_count()
            delta = 2 * left_neighbours - internal_degree[v]
            internal_loss += -delta if (left >> v) & 1 else delta
            left ^= 1 << v
        loss = internal_loss + sum(
            min(x, degree[v] - x)
            for v in independent
            for x in [(graph[v] & left).bit_count() + (extra[v] & left).bit_count()]
        )
        best = min(best, loss)
    return best, len(independent), 1 << (len(cover) - 1)


def small_census():
    for r, total, expected in [
        (3, 0, -1),
        (4, 11, 0),
        (5, 20, 2),
        (6, 39, 2),
        (7, 77, 6),
    ]:
        sets = 0
        worst = -1
        for A in range(0, 1 << r, 2):
            if any(((A >> i) ^ (A >> (-i % r))) & 1 for i in range(r)):
                continue
            for B in range(1 << r):
                valency = A.bit_count() + B.bit_count()
                if not 1243 * (2 * r) < 5000 * valency or not 10000 * valency < 3197 * (
                    2 * r
                ):
                    continue
                g = dihedral(r, A, B)
                if is_triangle_free(g):
                    sets += 1
                    worst = max(worst, optimal_by_cover(g)[0])
        assert (sets, worst) == (total, expected)
    print("Independent small census matches orders 6, 8, 10, 12, 14.")


def excludes_clebsch(graph):
    # Every ordered Clebsch pentagon is equivalent to ROOTS by relabelling
    # and translating the five distinct generators in the target.
    roots = next(pentagons(graph))
    domains = [65535] * len(graph)
    for v, image in zip(roots, ROOTS):
        domains[v] = 1 << image
    target = [sum(1 << (x ^ s) for s in GENERATORS) for x in range(16)]
    while all(domains):
        old = domains[:]
        for v, row in enumerate(graph):
            for u in neighbours(row):
                options = 0
                for image in neighbours(old[u]):
                    options |= target[image]
                domains[v] &= options
        if domains == old:
            return False
    return True


def verify_d17_dual():
    # Omit the offset-4 reflection. Give the remaining reflection edges
    # weight 2 and all rotation edges weight 1 in the dual objective.
    kept = 313 ^ (1 << 4)
    support = dihedral(17, 3264, kept)
    extra = dihedral(17, 0, kept)
    total = sum(x.bit_count() for row in (support, extra) for x in row) // 2
    loss, independence, count = optimal_by_cover(support, extra)
    assert (total, loss) == (204, 56)
    print(
        f"D17 dual: exact minimum {loss}/{total}, independent set size {independence}, {count} cover assignments.",
        flush=True,
    )


def main():
    small_census()
    for r, A, B, value in [(13, 720, 45, 24), (17, 3264, 313, 36)]:
        g = dihedral(r, A, B)
        assert is_triangle_free(g) and maximal(g) and excludes_clebsch(g)
        optimum, independence, cases = optimal_by_cover(g)
        assert optimum == value
        print(
            f"order {2 * r}, exact loss {optimum}, independent set size {independence}, {cases} cover cuts",
            flush=True,
        )

    g = dihedral(17, 3264, 313)
    cycles = list(pentagons(g))
    root_cycles = [c for c in cycles if 0 in c]
    assert (len(root_cycles), len(cycles)) == (450, 3060)
    assert solve(g, root_cycles, split=True) == (450, 241)
    assert solve(g, root_cycles, split=True, fix_roots=True) == (450, 241)
    roots = (0, 6, 12, 1, 7)
    labels = [
        0,
        10,
        1,
        1,
        13,
        13,
        1,
        2,
        14,
        14,
        2,
        2,
        5,
        0,
        10,
        12,
        0,
        1,
        8,
        14,
        4,
        2,
        2,
        14,
        3,
        15,
        5,
        0,
        0,
        10,
        12,
        0,
        13,
        1,
    ]
    assert tuple(labels[v] for v in roots) == ROOTS
    for v, label in enumerate(labels):
        for u in roots:
            if (g[v] >> u) & 1:
                assert (label ^ labels[u]) in GENERATORS
    edges = [(u, v) for u, row in enumerate(g) for v in neighbours(row) if u < v]
    score = len(edges) + sum(penalty(labels[u], labels[v]) for u, v in edges)
    assert score == 209
    print(
        "D17: 3060 pentagons, 450 through the identity; exact-profile minimum 241, relaxed label score 209."
    )


if __name__ == "__main__":
    main()
    verify_d17_dual()
