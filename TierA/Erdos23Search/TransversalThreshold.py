"""Replay obstructions to the fair-transversal and single-neighborhood cuts."""

from fractions import Fraction

from PrismOptimizer import from_graph6
from PrismSeparation import RECORD

INSTANCES = (
    (5, 4, 1, 3, 7, 7, 5, 3, 8, 5, 4),
    (11, 11, 2, 7, 20, 15, 14, 8, 20, 15, 11),
)


def evaluate(weights):
    n = len(weights)
    edges = sorted(from_graph6(RECORD, n))
    masks = range(1 << n)
    neighbors = [0] * n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    assert all(not neighbors[i] & neighbors[j] for i, j in edges)
    mass = [sum(w for i, w in enumerate(weights) if s >> i & 1) for s in masks]
    edge_mass = [weights[i] * weights[j] for i, j in edges]
    # A transversal's complement admits a proper binary cut exactly when all
    # edges lost by some cut have at least one endpoint in the transversal.
    lost = [
        sum(1 << e for e, (i, j) in enumerate(edges) if ((c >> i ^ c >> j) & 1) == 0)
        for c in masks
    ]
    cut_loss = [
        sum(w for e, w in enumerate(edge_mass) if mask >> e & 1) for mask in lost
    ]
    transversals = []
    incidences = []
    for t in sorted(masks, key=int.bit_count):
        if any(t & u == u for u in transversals):
            continue
        incident = sum(
            1 << e for e, (i, j) in enumerate(edges) if (t >> i | t >> j) & 1
        )
        if any(mask & ~incident == 0 for mask in lost):
            transversals.append(t)
            incidences.append(
                sum(w for e, w in enumerate(edge_mass) if incident >> e & 1)
            )

    # Independent verification by searching actual signs separately and
    # checking induced subgraphs with a breadth-first two-coloring.
    def bipartite_outside(t):
        colors = {}
        for i in range(n):
            if t >> i & 1 or i in colors:
                continue
            colors[i] = 0
            queue = [i]
            for u in queue:
                for v in range(n):
                    if not (neighbors[u] >> v & 1) or t >> v & 1:
                        continue
                    if v not in colors:
                        colors[v] = 1 - colors[u]
                        queue.append(v)
                    elif colors[u] == colors[v]:
                        return False
        return True

    assert all(
        bipartite_outside(t) == any(u & t == u for u in transversals) for t in masks
    )
    assert min(cut_loss) == min(cut_loss[: (1 << (n - 1))])
    total = sum(weights)
    result = {
        "order": total,
        "edges": sum(edge_mass),
        "density": Fraction(2 * sum(edge_mass), total**2),
        "threshold": Fraction(total**2, 25),
        "min_transversal": min(mass[t] for t in transversals),
        "min_incident_edges": min(incidences),
        "min_neighborhood_cut": min(cut_loss[m] for m in neighbors),
        "true_optimum": min(cut_loss),
    }
    assert 7 in transversals and mass[7] == result["min_transversal"]
    assert Fraction(1243, 5000) < result["density"] < Fraction(3197, 10000)
    assert result["min_neighborhood_cut"] > result["threshold"]
    assert Fraction(result["min_incident_edges"], 2) > result["threshold"]
    assert result["true_optimum"] <= result["threshold"]
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for weights in INSTANCES:
        print(evaluate(weights))
