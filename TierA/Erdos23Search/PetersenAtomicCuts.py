"""Replay the weighted Petersen obstruction to exact-half atomic five-cut recursion."""

from itertools import combinations

VERTICES = list(combinations(range(5), 2))
EDGES = [
    (i, j)
    for i, j in combinations(range(10), 2)
    if set(VERTICES[i]).isdisjoint(VERTICES[j])
]
WEIGHTS = [5, 5, 5, 6, 6, 5, 1, 5, 6, 6]


def monochromatic(mask, i, j):
    return (mask >> i ^ mask >> j) & 1 == 0


def cost(weights, edges):
    return sum(weights[i] * weights[j] for i, j in edges)


def cut_loss(weights, mask):
    return cost(weights, [(i, j) for i, j in EDGES if monochromatic(mask, i, j)])


def unlimited_defects(shore):
    inside = [edge for edge in EDGES if monochromatic(shore, *edge)]
    cross = [edge for edge in EDGES if edge not in inside]
    best = sum(WEIGHTS) ** 2
    # Choose cross edges required to have equal endpoint labels. Their connected
    # components force equality. Giving each component its own label attains the
    # smallest same-shore cost with exactly these labels along the chosen edges.
    for choice in range(1 << len(cross)):
        labels = list(range(10))
        for k, (i, j) in enumerate(cross):
            if choice >> k & 1:
                p, q = labels[i], labels[j]
                labels = [p if t == q else t for t in labels]
        failed = [(i, j) for i, j in inside if labels[i] == labels[j]]
        failed += [(i, j) for i, j in cross if labels[i] != labels[j]]
        best = min(best, cost(WEIGHTS, failed))
    return best


def main():
    W = sum(WEIGHTS)
    m = cost(WEIGHTS, EDGES)
    assert (W, m) == (50, 377) and 2486 * W**2 < 20000 * m < 3197 * W**2
    halves = [
        s
        for s in range(1 << 10)
        if 2 * sum(w for k, w in enumerate(WEIGHTS) if s >> k & 1) == W
    ]
    assert halves == [167, 856]
    S = halves[0]
    assert unlimited_defects(S) == 65
    # A three-label witness for the exact optimum with any number of labels.
    label = [0, 0, 1, 1, 2, 1, 1, 1, 1, 0]
    failed = [
        (i, j) for i, j in EDGES if monochromatic(S, i, j) == (label[i] == label[j])
    ]
    assert cost(WEIGHTS, failed) == 65
    x = [w * (S >> k & 1) for k, w in enumerate(WEIGHTS)]
    y = [w - z for w, z in zip(WEIGHTS, x)]
    assert (
        min(cut_loss(x, c) for c in range(512))
        == min(cut_loss(y, c) for c in range(512))
        == 0
    )
    assert m + 2 * 65 == 507 and 5 * 507 > W**2
    assert min(cut_loss(WEIGHTS, c) for c in range(512)) == 65

    # Split one twin class, assigning every other class intact to one shore.
    x = [5, 5, 5, 0, 6, 0, 0, 0, 0, 4]
    y = [w - z for w, z in zip(WEIGHTS, x)]
    assert sum(x) == sum(y) == 25 and min(y) >= 0
    label = [0, 1, 0, 2, 2, 1, 1, 0, 0, 0]
    q = sum(
        x[i] * x[j] + y[i] * y[j] if label[i] == label[j] else x[i] * y[j] + y[i] * x[j]
        for i, j in EDGES
    )
    assert (q, cut_loss(x, 19), cut_loss(y, 160), m + 2 * q) == (47, 0, 0, 471)
    print(
        "Atomic halves 167 and 856. Minimum prism defect, for unlimited labels, is 65."
    )
    print(
        "Five-cut numerator 507 exceeds 500. The actual minimum loss is 65 (target 100)."
    )
    print(
        "On the 50-vertex blowup a one-class split gives numerator 471, defect 47, and zero internal losses."
    )


if __name__ == "__main__":
    main()
