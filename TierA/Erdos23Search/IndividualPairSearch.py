"""Compare all single coordinates of the three-cut construction, residual or global."""

from fractions import Fraction

from PairSurplusSearch import check as check_pair
from PairSurplusSearch import independent_sets
from PrismOptimizer import from_graph6
from ThreeColorSearch import classes, colorings, monoloss

JOINT_RECORD = "OpOZKpOIKG_YIJ@SI?KCD"
JOINT_WEIGHTS = (99, 94, 8, 94, 8, 99, 94, 94, 101, 43, 103, 100, 45, 1, 1, 1)


def scaffold():
    edges = [(i, (i + 1) % 6) for i in range(6)]
    pattern = (0, 1, 0, 1, 2)
    for side in (0, 1):
        first = 6 + 5 * side
        for i, p in enumerate(pattern):
            edges.append((first + i, first + (i + 1) % 5))
            edges.append((first + i, 2 * p + side))
    return sorted(tuple(sorted(edge)) for edge in edges), [5] * 6 + [1] * 10


def available(n, edges):
    full = (1 << n) - 1
    independent = independent_sets(n, edges)
    parts = list(colorings(n, edges))
    if not parts:
        raise ValueError("The whole graph must admit three colors for this comparison")
    bipartite = bytearray(1 << n)
    for i in independent:
        for j in independent:
            bipartite[i | j] = 1
    # A globally attainable shore lies in the union of an entire proper color
    # class and an independent set. Mark such unions and all their submasks.
    global_good = bytearray(1 << n)
    palette = {c for part in parts for c in classes(part)}
    for c in palette:
        for i in independent:
            global_good[c | i] = 1
    for v in range(n):
        bit = 1 << v
        for s in range(1 << n):
            if not s & bit and global_good[s | bit]:
                global_good[s] = 1
    assert all(not global_good[s] or bipartite[s] for s in range(full + 1))
    return independent, bipartite, global_good, parts


def compare(weights, edges):
    n = len(weights)
    full = (1 << n) - 1
    _, bipartite, globally_good, parts = available(n, edges)
    opt = {}
    counts = {"unrestricted": 0, "residual": 0, "global": 0}
    for mask in range(1 << (n - 1)):
        value = monoloss(edges, weights, mask)
        tests = {
            "unrestricted": True,
            "residual": bipartite[mask] or bipartite[full ^ mask],
            "global": globally_good[mask] or globally_good[full ^ mask],
        }
        for name, ok in tests.items():
            if ok:
                counts[name] += 1
                if name not in opt or (value, mask) < opt[name]:
                    opt[name] = value, mask
    m = sum(weights[i] * weights[j] for i, j in edges)
    order = sum(weights)
    return {
        "order": order,
        "edges": m,
        "density": Fraction(2 * m, order**2),
        "target": Fraction(order**2, 25),
        "type_partitions": len(parts),
        "cut_counts": counts,
        "cut_minima_and_masks": opt,
    }


def check_characterization():
    # Compare the exact characterizations with literal coordinate construction
    # on a five-cycle, and on a 5-wheel (which itself needs four colors) minus
    # two spokes, leaving a concrete three-colorable test with triangles.
    tests = [
        (5, [(i, (i + 1) % 5) for i in range(5)]),
        (6, [(i, (i + 1) % 5) for i in range(5)] + [(5, 0), (5, 1), (5, 3)]),
    ]
    for n, edges in tests:
        independent, bipartite, global_good, parts = available(n, edges)
        full = (1 << n) - 1
        residual_direct = set()
        global_direct = set()
        palette = {c for part in parts for c in classes(part)}
        for s in independent:
            for t in independent:
                if s & t:
                    continue
                rest = full ^ (s | t)
                global_direct.update(t | (h & rest) for h in palette)
                for h in independent:
                    if h & ~rest or not bipartite[rest ^ h]:
                        continue
                    residual_direct.add(t | h)
        assert residual_direct == {m for m in range(1 << n) if bipartite[m]}
        assert global_direct == {m for m in range(1 << n) if global_good[m]}


def main():
    check_characterization()
    edges, w = scaffold()
    control = compare(w, edges)
    assert control["order"] == 40 and control["edges"] == 210
    assert control["cut_minima_and_masks"]["unrestricted"][0] == 10
    assert control["cut_minima_and_masks"]["residual"][0] == 13
    print("Pentagon scaffold", control)
    edges = sorted(from_graph6(JOINT_RECORD, 16))
    witness = check_pair(JOINT_RECORD, JOINT_WEIGHTS)
    test = compare(JOINT_WEIGHTS, edges)
    assert (
        test["cut_minima_and_masks"]["unrestricted"][0]
        == witness["true_minimum"]
        == 28520
    )
    assert witness["max_surplus"] == 29989 and witness["best_merge"] == 45242
    assert witness["three_cut_average"] == 38835 and test["target"] == 38809
    assert Fraction(1243, 5000) < test["density"] < Fraction(3197, 10000)
    print("Joint obstruction", witness)
    print("Individual cuts on the joint obstruction", test)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
