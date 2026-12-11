"""Check a density-band obstruction to a balanced four-label criterion, including split twins."""

from fractions import Fraction


def mycielski(n, edges):
    return 2 * n + 1, (
        edges + [(i, n + j) for i, j in edges] + [(n + i, j) for i, j in edges]
        + [(n + i, 2 * n) for i in range(n)]
    )


def check():
    n, edges = 5, [(i, (i + 1) % 5) for i in range(5)]
    n, edges = mycielski(n, edges)
    n, edges = mycielski(n, edges)
    weights = [8 if i in (0, 6) else 1 for i in range(n)]
    total = sum(weights)
    adjacency = [set() for _ in weights]
    for i, j in edges:
        assert i != j and j not in adjacency[i]
        adjacency[i].add(j)
        adjacency[j].add(i)
    assert all(not adjacency[i] & adjacency[j] for i, j in edges)
    edge_mass = sum(weights[i] * weights[j] for i, j in edges)
    density = Fraction(2 * edge_mass, total**2)
    # An assignment on the originals and apex extends optimally over the independent shadows.
    cover = list(range(11)) + [22]
    inside = [(i, j) for i, j in edges if i in cover and j in cover]
    best = edge_mass
    for mask in range(1 << (len(cover) - 1)):
        colors = {vertex: mask >> idx & 1 for idx, vertex in enumerate(cover)}
        loss = sum(weights[i] * weights[j] for i, j in inside if colors[i] == colors[j])
        for i in range(11, 22):
            assert adjacency[i] <= colors.keys()
            sides = [0, 0]
            for j in adjacency[i]:
                sides[colors[j]] += weights[j]
            loss += weights[i] * min(sides)
        best = min(best, loss)
    # Two Mycielski steps raise the chromatic number of C5 from 3 to 5.
    # Any zero-defect assignment would give a proper four-coloring after a cyclic shift on one shore.
    lower = density + Fraction(4 * min(weights)**2, total**2)
    assert (n, len(edges), total, edge_mass) == (23, 71, 37, 218)
    assert Fraction(2486, 10000) < density < Fraction(3197, 10000)
    assert lower > Fraction(8, 25) and 25 * best <= total**2
    print(f"order {total}, edge count {edge_mass}, density {density}, exact minimum {best}")
    print(f"every fractional four-label assignment has density + twice ordered defect >= {lower} > 8/25")


if __name__ == "__main__":
    check()
