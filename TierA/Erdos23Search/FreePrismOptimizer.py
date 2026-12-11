"""Exact joint four-label optimizer for the free-shore Erdős 23 test."""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

from PrismOneDefect import one_defect_optimum
from PrismOptimizer import from_graph6


@dataclass(frozen=True)
class Block:
    u: int
    v: int
    equal: bool
    cost: int  # four times the unordered mass of this block


def candidates(weights, ceiling):
    """Whole shores and possible stationary points, modulo swapping the shores."""
    total = sum(weights)
    vertices = [v for v, w in enumerate(weights) if w]
    for mask in range(1 << len(vertices)):
        if ceiling() == 0:
            return
        x = [0] * len(weights)
        for bit, v in enumerate(vertices):
            if mask >> bit & 1:
                x[v] = 4 * weights[v]
        gap = sum(x) - 2 * total
        if gap > 0:
            continue
        if gap**2 < ceiling():
            yield tuple(x), gap
        for v in vertices:
            if x[v]:
                continue
            # On this line q(t) = a + kt with k integral. At an interior
            # minimum, 4s - 2W = -25k. Here x already uses quarter units.
            radius = isqrt(max(0, ceiling() - 1))
            first = 25 * (max(gap, -radius - 1) // 25 + 1)
            last = min(0, gap + 4 * weights[v] - 1)
            for new_gap in range(first, last + 1, 25):
                if new_gap**2 < ceiling():
                    x[v] = new_gap - gap
                    yield tuple(x), new_gap
            x[v] = 0


def edge_blocks(edges, weights, x):
    n = len(weights)
    rows = []
    for i, j in edges:
        for side, a in enumerate((x[i], 4 * weights[i] - x[i])):
            for other, b in enumerate((x[j], 4 * weights[j] - x[j])):
                if a and b:
                    assert a * b % 4 == 0
                    rows.append(
                        Block(i + side * n, j + other * n, side != other, a * b // 4)
                    )
    return rows


def four_color(neighbors):
    """Exact four-colorability of the inequality graph after equalities are contracted."""
    labels = {}

    def extend(used):
        if len(labels) == len(neighbors):
            return True
        forbidden = {
            v: {labels[j] for j in adj if j in labels}
            for v, adj in neighbors.items()
            if v not in labels
        }
        v = max(forbidden, key=lambda j: (len(forbidden[j]), len(neighbors[j]), -j))
        for color in range(min(4, used + 1)):
            if color not in forbidden[v]:
                labels[v] = color
                if extend(max(used, color + 1)):
                    return True
                del labels[v]
        return False

    return labels if extend(0) else None


def constraints(rows, dropped, count):
    """Find labels or return retained constraints of which at least one must fail."""
    parent = list(range(count))
    forest = [[] for _ in parent]

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for h, e in enumerate(rows):
        if e.equal and not (dropped >> h & 1):
            a, b = root(e.u), root(e.v)
            if a != b:
                parent[a] = b
                forest[e.u].append((e.v, h))
                forest[e.v].append((e.u, h))
    components = [root(v) for v in range(count)]
    neighbors = {}
    for h, e in enumerate(rows):
        if e.equal or dropped >> h & 1:
            continue
        a, b = components[e.u], components[e.v]
        if a == b:
            # The unique forest path forces the two endpoints of e equal.
            paths = {e.u: ()}
            queue = [e.u]
            for v in queue:
                if v == e.v:
                    return None, (h, *paths[v])
                for j, k in forest[v]:
                    if j not in paths:
                        paths[j] = (*paths[v], k)
                        queue.append(j)
            raise AssertionError("Missing path in equality component")
        neighbors.setdefault(a, set()).add(b)
        neighbors.setdefault(b, set()).add(a)
    colors = four_color(neighbors)
    if colors is None:
        # A four-coloring may require breaking an equality or an inequality.
        return None, tuple(h for h in range(len(rows)) if not dropped >> h & 1)
    return tuple(colors.get(c, 0) for c in components), ()


def greedy_labels(rows, count):
    """Build a feasible incumbent. The exact lower bound uses no heuristic decisions."""
    adj = [[] for _ in range(count)]
    for e in rows:
        adj[e.u].append((e.v, e.equal, e.cost))
        adj[e.v].append((e.u, e.equal, e.cost))
    order = sorted(range(count), key=lambda v: -sum(w for _, _, w in adj[v]))

    def price(v, c, colors):
        return sum(
            w for j, equal, w in adj[v] if colors[j] >= 0 and (c == colors[j]) != equal
        )

    result = None
    for sequence in (order, list(reversed(order))):
        colors = [-1] * count
        for v in sequence:
            colors[v] = min(range(4), key=lambda c: price(v, c, colors))
        changed = True
        while changed:
            changed = False
            for v in sequence:
                c = min(range(4), key=lambda c: price(v, c, colors))
                if price(v, c, colors) < price(v, colors[v], colors):
                    colors[v] = c
                    changed = True
        loss = sum(e.cost for e in rows if (colors[e.u] == colors[e.v]) != e.equal)
        if result is None or loss < result[0]:
            result = loss, tuple(colors)
    return result


def bounded_labels(rows, count, budget):
    """Exact best labeling at cost ≤ budget. Costs count four times unordered defect."""
    best = budget + 1
    witness = None
    visited = set()

    def visit(dropped, paid):
        nonlocal best, witness
        if paid >= best or dropped in visited:
            return
        visited.add(dropped)
        labels, conflict = constraints(rows, dropped, count)
        if labels is not None:
            actual = sum(
                e.cost for e in rows if (labels[e.u] == labels[e.v]) != e.equal
            )
            assert actual <= paid
            if actual < best:
                best, witness = actual, labels
            return
        for h in sorted(conflict, key=lambda h: rows[h].cost):
            price = paid + rows[h].cost
            if price < best:
                visit(dropped | (1 << h), price)

    visit(0, 0)
    return None if witness is None else (best, witness)


def evaluate(weights, edges, x, left, right):
    """Evaluate the original normalized real-valued objective, independently of the search."""
    total = sum(weights)
    y = [w - a for w, a in zip(weights, x)]
    if len(x) != len(weights) or any(v < 0 for v in (*x, *y)):
        raise ValueError("Invalid first-shore masses")
    if any(
        len(labels) != len(weights) or any(v not in range(4) for v in labels)
        for labels in (left, right)
    ):
        raise ValueError("Invalid four-label assignment")
    q = Fraction(0)
    for i, j in edges:
        q += (left[i] == left[j]) * x[i] * x[j] + (right[i] == right[j]) * y[i] * y[j]
        q += (left[i] != right[j]) * x[i] * y[j] + (right[i] != left[j]) * y[i] * x[j]
    density = Fraction(2 * sum(weights[i] * weights[j] for i, j in edges), total**2)
    shore = Fraction(sum(x), total)
    score = density + 4 * q / total**2 + Fraction(8, 25) * (shore - Fraction(1, 2)) ** 2
    return score, q, density, shore


def optimize(weights, edges):
    """Minimize over all real allocations and both four-label maps. Integer weights need positive total."""
    if any(type(w) is not int or w < 0 for w in weights) or sum(weights) == 0:
        raise ValueError("Expected nonnegative integer weights with positive total")
    n = len(weights)
    edges = tuple(sorted({tuple(sorted(e)) for e in edges}))
    if any(not 0 <= i < j < n for i, j in edges):
        raise ValueError("Expected loop-free edges on the supplied vertex set")
    total = sum(weights)
    mass = sum(weights[i] * weights[j] for i, j in edges)
    # Numerator of the variable part is 50*(4q)+(4s-2W)^2.
    # The original score adds 100m and divides by 50W².
    best = 200 * mass + (2 * total) ** 2
    witness = ((0,) * n, (0,) * (2 * n))
    zero_checks = bounded_checks = 0

    # Two vertex orders supply inexpensive feasible balanced bounds.
    for order in (range(n), sorted(range(n), key=lambda i: -weights[i])):
        x = [0] * n
        remaining = 2 * total
        for i in order:
            x[i] = min(4 * weights[i], remaining)
            remaining -= x[i]
        q4, labels = greedy_labels(edge_blocks(edges, weights, x), 2 * n)
        if 50 * q4 < best:
            best, witness = 50 * q4, (tuple(x), labels)

    # Zero defect implies a proper four-coloring: select any occupied fragment per
    # vertex and add one modulo four to the colors of the second-shore fragments.
    support = {i: set() for i in range(n) if weights[i]}
    for i, j in edges:
        if i in support and j in support:
            support[i].add(j)
            support[j].add(i)
    proper = four_color(support)
    lower_q4 = 0
    if proper is None:
        # Every projected ordinary four-coloring costs at least the minimum
        # monochromatic edge mass. Its expected cost under randomized fragment
        # selection is at most q. The all-one-shore assignment attains min q.
        ordinary = [
            Block(i, j, False, 4 * weights[i] * weights[j])
            for i, j in edges
            if weights[i] and weights[j]
        ]
        inc, colors = greedy_labels(ordinary, n)
        found = bounded_labels(ordinary, n, inc - 1)
        if found is not None:
            inc, colors = found
        lower_q4 = inc
        candidate = 50 * inc + (2 * total) ** 2
        if candidate < best:
            best, witness = candidate, ((0,) * n, (0,) * n + colors)

    floor_certificate = one_defect_optimum(weights, edges, lower_q4)
    atomic_tests = 0
    if floor_certificate is not None:
        best, witness, atomic_tests = floor_certificate

    def ceiling():
        return best - 50 * lower_q4

    if best and proper is not None:
        for x, gap in candidates(weights, ceiling):
            rows = edge_blocks(edges, weights, x)
            zero_checks += 1
            labels, _ = constraints(rows, 0, 2 * n)
            if labels is not None:
                best, witness = gap**2, (x, labels)
                if best == 0:
                    break
    if best and floor_certificate is None:
        for x, gap in candidates(weights, ceiling):
            budget = (best - 1 - gap**2) // 50
            rows = edge_blocks(edges, weights, x)
            if not any(row.cost <= budget for row in rows):
                # All cheaper assignments have zero defect, already checked above.
                continue
            bounded_checks += 1
            feasible = bounded_labels(rows, 2 * n, budget)
            if feasible is not None:
                q4, labels = feasible
                best, witness = 50 * q4 + gap**2, (x, labels)
                if best == 0:
                    break
    x4, labels = witness
    x = tuple(Fraction(v, 4) for v in x4)
    score, q, density, shore = evaluate(weights, edges, x, labels[:n], labels[n:])
    assert score == Fraction(100 * mass + best, 50 * total**2)
    return {
        "score": score,
        "density": density,
        "unordered_defect": q,
        "left_mass_fraction": shore,
        "left_masses": x,
        "left_labels": labels[:n],
        "right_labels": labels[n:],
        "variable_numerator": best,
        "four_color_defect_lower_bound": Fraction(lower_q4, 4),
        "atomic_homomorphism_checks": atomic_tests,
        "zero_checks": zero_checks,
        "bounded_checks": bounded_checks,
    }


def example(name):
    if name == "fourteen":
        return [1] * 14, set(from_graph6("MQYRKv?KGWeDHWBG?", 14)) - {(2, 6)}
    if name == "mycielski":
        from FractionalPrismBarrier import mycielski

        n, edges = 5, [(i, (i + 1) % 5) for i in range(5)]
        n, edges = mycielski(n, edges)
        n, edges = mycielski(n, edges)
        return [8 if i in (0, 6) else 1 for i in range(n)], edges
    if name == "seven":
        return [1] * 7, [(i, (i + 1) % 7) for i in range(7)]
    raise ValueError("Unknown example")


def check_small():
    # Exhaustively compare the label search with direct 4^k labeling on signed constraints.
    for mask in range(1 << 6):
        pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        rows = [
            Block(i, j, bool(mask >> h & 1), 1 + h % 3)
            for h, (i, j) in enumerate(pairs)
        ]
        best = min(
            sum(r.cost for r in rows if (c[r.u] == c[r.v]) != r.equal)
            for c in product(range(4), repeat=4)
        )
        result = bounded_labels(rows, 4, best)
        assert result is not None and result[0] == best
        if best:
            assert bounded_labels(rows, 4, best - 1) is None

    # Even with all equalities contracted, a true K5 needs one failed inequality.
    rows = [Block(i, j, False, 1) for i in range(5) for j in range(i + 1, 5)]
    assert bounded_labels(rows, 5, 0) is None and bounded_labels(rows, 5, 1)[0] == 1
    for weights, edges in [
        ([0, 2], []),
        ([1, 2, 4], [(0, 1), (1, 2)]),
        ([2, 1, 3, 1], [(0, 1), (1, 2), (2, 3)]),
    ]:
        out = optimize(weights, edges)
        assert out["score"] == out["density"]
    # Independent coordinate search on the full quarter grid, without the slope
    # filter, contracts no equality constraints and checks all occupied-cell colors.
    for weights, edges in [
        ([1, 1, 1, 1], [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        ([7, 1, 2, 1], [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        ([1] * 5, [(i, j) for i in range(5) for j in range(i + 1, 5)]),
    ]:
        n = len(weights)
        optimum = None
        for v in range(n):
            other = [u for u in range(n) if u != v]
            for full in product((0, 1), repeat=n - 1):
                x = [0] * n
                for j, side in zip(other, full):
                    x[j] = 4 * weights[j] * side
                for first_mass in range(4 * weights[v] + 1):
                    x[v] = first_mass
                    gap = sum(x) - 2 * sum(weights)
                    if gap > 0:
                        continue
                    cells = [
                        (side, i)
                        for i in range(n)
                        for side, amount in enumerate((x[i], 4 * weights[i] - x[i]))
                        if amount
                    ]
                    ids = {cell: k for k, cell in enumerate(cells)}
                    rows = [
                        (ids[(s, i)], ids[(t, j)], s != t, a * b // 4)
                        for i, j in edges
                        for s, a in enumerate((x[i], 4 * weights[i] - x[i]))
                        for t, b in enumerate((x[j], 4 * weights[j] - x[j]))
                        if a and b
                    ]
                    for tail in product(range(4), repeat=len(cells) - 1):
                        colors = (0, *tail)
                        score = gap**2 + 50 * sum(
                            price
                            for u, z, equal, price in rows
                            if (colors[u] == colors[z]) != equal
                        )
                        if optimum is None or score < optimum:
                            optimum = score
        assert optimize(weights, edges)["variable_numerator"] == optimum

    seven = optimize(*example("seven"))
    assert seven["score"] == Fraction(2, 7) and seven["unordered_defect"] == 0
    # Independent lower bound on the 14-vertex case. Every bisection has
    # a pentagon with four crossing edges. Its four forced equalities force
    # equal labels on the ends of the remaining same-shore edge.
    from TwoSplitPrism import decode

    w, es = example("fourteen")
    assert es == decode("MQYRKv?KGWeDHWBG?") - {(2, 6)}
    pentagons = set()
    adj = [{i for i in range(14) if tuple(sorted((i, j))) in es} for j in range(14)]
    for a in range(14):
        for b in adj[a]:
            for c in adj[b] - {a}:
                for d in adj[c] - {a, b}:
                    for e in (adj[d] & adj[a]) - {a, b, c}:
                        cycle = (a, b, c, d, e)
                        if a == min(cycle) and b < e:
                            pentagons.add(cycle)
    assert len(pentagons) == 78
    count = 0
    for shore in combinations(range(14), 7):
        S = set(shore)
        assert any(
            sum((i in S) != (j in S) for i, j in zip(c, c[1:] + c[:1])) == 4
            for c in pentagons
        )
        count += 1
    assert count == 3432
    result = optimize(w, es)
    assert result["score"] == Fraction(779, 2450)
    assert (
        result["left_mass_fraction"] == Fraction(3, 7)
        and result["unordered_defect"] == 0
    )
    hard = optimize(*example("mycielski"))
    assert hard["score"] == Fraction(11018, 34225)
    assert hard["four_color_defect_lower_bound"] == hard["unordered_defect"] == 1
    assert hard["left_mass_fraction"] == Fraction(17, 37)
    print(
        "Verified 64 signed four-node systems, K5 palette obstruction, three weighted fixtures, three full quarter-grid brute-force controls, C7 and all 3,432 bisections of the 14-vertex witness and the positive-defect Mycielski optimum."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--example", choices=("fourteen", "seven", "mycielski"))
    source.add_argument("--graph6")
    source.add_argument("--self-test", action="store_true")
    parser.add_argument(
        "--weights", help="Comma-separated integer weights, in vertex order"
    )
    args = parser.parse_args()
    if args.self_test:
        check_small()
        return
    if args.example:
        weights, edges = example(args.example)
    else:
        if not args.weights:
            parser.error("--graph6 requires --weights")
        weights = [int(v) for v in args.weights.split(",")]
        edges = from_graph6(args.graph6, len(weights))
    out = optimize(weights, edges)
    print(json.dumps(out, default=str, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
