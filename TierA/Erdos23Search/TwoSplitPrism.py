"""Replay two strict separations between one-split and two-split four-label defects."""

from itertools import combinations


def decode(code):
    n = ord(code[0]) - 63
    pairs = ((i, j) for j in range(n) for i in range(j))
    return {
        (i, j)
        for k, (i, j) in enumerate(pairs)
        if (ord(code[1 + k // 6]) - 63) >> (5 - k % 6) & 1
    }


def allocations(weights):
    """One partial coordinate, when present, is determined even over the reals."""
    target = sum(weights) // 2
    result = set()
    for bits in range(1 << len(weights)):
        x = tuple(w if bits >> i & 1 else 0 for i, w in enumerate(weights))
        rest = target - sum(x)
        if rest == 0:
            result.add(x)
        for i, (v, w) in enumerate(zip(x, weights)):
            if v == 0 and 0 < rest < w:
                result.add(x[:i] + (rest,) + x[i + 1 :])
    return result


def blocks(edges, weights, x):
    result = []
    for i, j in sorted(edges):
        for s, a in enumerate((x[i], weights[i] - x[i])):
            for t, b in enumerate((x[j], weights[j] - x[j])):
                if a and b:
                    result.append(((s, i), (t, j), a * b))
    return result


def defect(rows, labels):
    return sum(
        weight
        for (s, i), (t, j), weight in rows
        if (s == t) == (labels[s][i] == labels[t][j])
    )


def possible(rows, drop):
    """Contract all retained equality edges and check the retained inequalities."""
    component = {v: v for a, b, _ in rows for v in (a, b)}
    for k, (a, b, _) in enumerate(rows):
        if k != drop and a[0] != b[0]:
            first, second = component[a], component[b]
            if first != second:
                component = {
                    v: second if c == first else c for v, c in component.items()
                }
    return all(
        k == drop or a[0] != b[0] or component[a] != component[b]
        for k, (a, b, _) in enumerate(rows)
    )


def check(edges, weights, lower, allocations_count, checks, witnesses):
    n = len(weights)
    assert all(
        (i, j) not in edges or (j, k) not in edges or (i, k) not in edges
        for i, j, k in combinations(range(n), 3)
    )
    mass = sum(weights[i] * weights[j] for i, j in edges)
    assert 2486 * sum(weights) ** 2 < 20_000 * mass < 3197 * sum(weights) ** 2
    halves = allocations(weights)
    assert len(halves) == allocations_count
    checked = 0
    for x in halves:
        rows = blocks(edges, weights, x)
        costs = sorted(w for _, _, w in rows)
        # Any set of failed blocks cheaper than the lower bound has size at most one.
        assert costs[0] + costs[1] >= lower
        cheap = [i for i, (_, _, w) in enumerate(rows) if w < lower]
        for drop in [None, *cheap]:
            assert not possible(rows, drop)
            checked += 1
    assert checked == checks
    for x, labels, optimum, split_count in witnesses:
        assert sum(x) * 2 == sum(weights)
        assert all(0 <= a <= b for a, b in zip(x, weights))
        partial = tuple(i for i, a in enumerate(x) if 0 < a < weights[i])
        assert len(partial) == split_count
        assert split_count < 2 or partial in edges
        assert all(0 <= label < 4 for side in labels for label in side)
        assert defect(blocks(edges, weights, x), labels) == optimum
    print(f"{n} vertices, mass {mass}, {len(halves)} allocations, {checked} checks")
    print(f"One-split optimum {lower}, two-split witness {witnesses[-1][2]}")


def interiors_possible(rows, drop):
    neighbors = {}
    for k, (a, b, _) in enumerate(rows):
        if a[0] == b[0] and k != drop:
            neighbors.setdefault(a, set()).add(b)
            neighbors.setdefault(b, set()).add(a)
    colors = {}
    for root in neighbors:
        if root in colors:
            continue
        queue = [root]
        colors[root] = 0
        for u in queue:
            for v in neighbors[u]:
                if v in colors:
                    if colors[v] == colors[u]:
                        return False
                else:
                    colors[v] = 1 - colors[u]
                    queue.append(v)
    return True


def check_joint(weights, counts, witnesses):
    edges = decode("JQY]@cYK_s?")
    boxes = allocations(weights)
    assert len(boxes) == counts[0]
    tested = 0
    for x in boxes:
        rows = blocks(edges, weights, x)
        assert min(w for _, _, w in rows) >= 4
        cheap = [k for k, (_, _, w) in enumerate(rows) if w < 8]
        # Total cost below eight allows one failed constraint of weight four,
        # in the prism assignment or in the independent interior cuts.
        interior_ok = interiors_possible(rows, None)
        for dropped in [None, *cheap]:
            assert not (interior_ok and possible(rows, dropped))
            tested += 1
        prism_ok = possible(rows, None)
        for dropped in cheap:
            a, b, _ = rows[dropped]
            if a[0] == b[0]:
                assert not (prism_ok and interiors_possible(rows, dropped))
                tested += 1
    assert tested == counts[1]
    for x, labels, masks, target, split_count in witnesses:
        assert 2 * sum(x) == sum(weights) and all(
            0 <= v <= w for v, w in zip(x, weights)
        )
        partial = tuple(i for i, a in enumerate(x) if 0 < a < weights[i])
        assert len(partial) == split_count and (split_count < 2 or partial in edges)
        assert all(0 <= c < counts[2] for side in labels for c in side)
        rows = blocks(edges, weights, x)
        interiors = sum(
            w
            for (s, i), (t, j), w in rows
            if s == t and (masks[s] >> i ^ masks[s] >> j) & 1 == 0
        )
        assert defect(rows, labels) + interiors == target
    print(
        f"Joint score with {counts[2]} labels. One-split optimum 8, two-split witness 7."
    )
    print(f"{len(boxes)} allocations, {tested} retained-constraint checks")


def main():
    check(
        decode("J@QBKv_T@W?"),
        (6, 4, 6, 6, 4, 8, 2, 6, 6, 10, 6),
        8,
        1882,
        2512,
        [
            (
                (0, 0, 6, 6, 0, 0, 2, 6, 0, 10, 2),
                ((0, 0, 0, 3, 0, 0, 1, 2, 0, 1, 1), (2, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0)),
                8,
                1,
            ),
            (
                (6, 4, 0, 0, 3, 8, 0, 0, 6, 0, 5),
                ((2, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0, 3, 2, 0, 3, 3)),
                7,
                2,
            ),
        ],
    )
    check(
        decode("MQYRKv?KGWeDHWBG?") - {(2, 6)},
        (2,) * 14,
        4,
        3432,
        3432,
        [
            (
                (2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 0),
                (
                    (2, 3, 1, 0, 0, 0, 2, 3, 0, 0, 0, 0, 2, 0),
                    (0, 0, 0, 3, 0, 2, 0, 0, 2, 1, 0, 1, 0, 0),
                ),
                4,
                0,
            ),
            (
                (2, 1, 2, 1, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0),
                (
                    (2, 1, 1, 2, 0, 0, 0, 0, 0, 3, 0, 3, 2, 0),
                    (0, 0, 0, 3, 1, 2, 1, 2, 0, 0, 3, 0, 0, 0),
                ),
                2,
                2,
            ),
        ],
    )

    check_joint(
        (4, 10, 6, 4, 4, 4, 6, 8, 10, 10, 6),
        (2008, 2008, 4),
        [
            (
                (0, 10, 0, 4, 4, 4, 0, 0, 10, 0, 4),
                ((0, 2, 0, 1, 0, 3, 0, 0, 2, 0, 2), (3, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0)),
                (24, 68),
                8,
                1,
            ),
            (
                (0, 10, 0, 3, 4, 4, 0, 0, 10, 0, 5),
                ((0, 2, 0, 1, 0, 3, 0, 0, 2, 0, 2), (3, 0, 0, 2, 0, 0, 2, 1, 0, 1, 0)),
                (24, 76),
                7,
                2,
            ),
        ],
    )
    check_joint(
        (8, 2, 4, 4, 4, 6, 6, 6, 2, 8, 10),
        (1756, 3204, 3),
        [
            (
                (8, 2, 0, 0, 4, 0, 6, 0, 0, 0, 10),
                ((1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2), (0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0)),
                (80, 12),
                8,
                0,
            ),
            (
                (8, 2, 0, 0, 3, 0, 6, 0, 2, 0, 9),
                ((1, 2, 0, 0, 1, 0, 0, 0, 2, 0, 2), (0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0)),
                (80, 28),
                7,
                2,
            ),
        ],
    )


if __name__ == "__main__":
    main()
