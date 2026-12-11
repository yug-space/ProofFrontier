"""Conditional cuts on induced matchings and an exact six-slot exclusion radius."""

from fractions import Fraction
from itertools import combinations, permutations

from clebsch_marginal import histogram
from paired_six import adjacency, colored_states


def scores(adj):
    """Sum the type indicator and its ordered monochromatic edge indicator."""
    total = 0
    loss = 0
    for a, b, c, d, x, y in permutations(range(6)):
        if not (adj[a] >> b & 1 and adj[c] >> d & 1):
            continue
        first = adj[a] | adj[b]
        second = adj[c] | adj[d]
        if first & ((1 << c) | (1 << d)):
            continue
        side = first & second
        total += 1
        loss += int(bool(adj[x] >> y & 1) and (side >> x & 1) == (side >> y & 1))
    return Fraction(total, 720), Fraction(loss, 720)


def matching_costs(adj):
    """Compute every matching cut directly in the original, unsampled graph."""
    n = len(adj)
    edges = [(x, y) for x, y in combinations(range(n), 2) if adj[x] >> y & 1]
    values = []
    for (a, b), (c, d) in combinations(edges, 2):
        first, second = adj[a] | adj[b], adj[c] | adj[d]
        if first & ((1 << c) | (1 << d)):
            continue
        side = first & second
        values.append(sum((side >> x & 1) == (side >> y & 1) for x, y in edges))
    return values


def min_tv_for_nonnegative(weights, score):
    """Exact minimum TV on the probability simplex to make a negative row zero."""
    deficit = -sum(p * h for p, h in zip(weights, score))
    assert deficit > 0 and max(score) > 0
    # Moving mass from a lowest remaining occupied row to a maximum row
    # gains the greatest attainable increase per unit of total variation.
    moved = Fraction(0)
    for h, p in sorted(zip(score, weights)):
        gain = max(score) - h
        if gain and p:
            change = min(p, deficit / gain)
            moved += change
            deficit -= gain * change
            if not deficit:
                return moved
    raise ArithmeticError("insufficient movable mass")


def main():
    graphs = [e for red, e in colored_states() if red == 0]
    counts = histogram(graphs)
    weights = [Fraction(int(w), 16**6) for w in counts]
    assert len(graphs) == 38 and sum(weights) == 1
    rows = [scores(adjacency(6, e)) for e in graphs]
    p = sum(w * place for w, (place, _) in zip(weights, rows))
    m = sum(w * cost for w, (_, cost) in zip(weights, rows))
    assert p == Fraction(15, 2048) and m / p == Fraction(1, 16)
    score = [cost - Fraction(2, 25) * place for place, cost in rows]
    margin = sum(w * h for w, h in zip(weights, score))
    radius = min_tv_for_nonnegative(weights, score)
    print(f"Clebsch: placement {p}, joint loss {m}, conditional {m / p}, row {margin}")
    print(
        f"Six-slot TV lower bound for every counterexample: {radius} ({float(radius):.8f})"
    )

    clebsch = [sum(1 << (v ^ s) for s in (1, 2, 4, 8, 15)) for v in range(16)]
    assert matching_costs(clebsch) == [8] * 60
    # C13(2,3) is maximal: every distinct nonadjacent pair has a common neighbour.
    circ = [sum(1 << ((v + s) % 13) for s in (-3, -2, 2, 3)) for v in range(13)]
    assert all(
        bool(circ[u] & circ[v]) != bool(circ[u] >> v & 1)
        for u, v in combinations(range(13), 2)
    )
    costs = matching_costs(circ)
    edges = [(u, v) for u, v in combinations(range(13), 2) if circ[u] >> v & 1]
    optimum = min(
        sum((s >> u & 1) == (s >> v & 1) for u, v in edges) for s in range(1 << 12)
    )
    assert min(costs) == 8 and optimum == 6
    print(f"C13(2,3): {len(costs)} induced matchings, best matching cut 8, optimum 6")


if __name__ == "__main__":
    main()
