"""Exact small-order cut certificate for a pentagon with bipartite complement."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product

PENTAGON_NEIGHBORS = tuple({(i - 1) % 5, (i + 1) % 5} for i in range(5))
# The kth pattern loses precisely the pentagon edge k,k+1.
CUTS = tuple(tuple(((i - k - 1) % 5) % 2 for i in range(5)) for k in range(5))


def compositions(total, size):
    if size == 1:
        yield (total,)
        return
    for v in range(total + 1):
        for tail in compositions(total - v, size - 1):
            yield (v,) + tail


def cylinder_bound(counts, masks, omitted=()):
    """Each count records double-neighbor vertices only. The five anchors add one each."""
    a = [v + 1 for v in counts]
    # Each exceptional vertex sees its own anchor mask. It can see a double
    # vertex only if their prescribed anchor neighborhoods are disjoint.
    caps = []
    for mask in masks:
        cap = [
            int(i in mask) + (c if mask.isdisjoint(PENTAGON_NEIGHBORS[i]) else 0)
            for i, c in enumerate(counts)
        ]
        if not mask:
            for i in omitted:
                cap[i] -= 1
        assert min(cap) >= 0
        caps.append(cap)
    best = sum(a) ** 2
    for k, cut in enumerate(CUTS):
        core = a[k] * a[(k + 1) % 5]
        for colors in product((0, 1), repeat=len(masks)):
            extra = sum(
                sum(cap[i] for i in range(5) if cut[i] == color)
                for color, cap in zip(colors, caps)
            )
            extra += sum(
                int(colors[i] == colors[j] and masks[i].isdisjoint(masks[j]))
                for i, j in combinations(range(len(masks)), 2)
            )
            best = min(best, core + extra)
    return best


def verify(n):
    vertices = 5 * n
    goal = n * n
    # If the cross incidence is below 2n², keep the outside bipartition
    # and choose the cheaper orientation of an alternating cut of the anchors.
    # For n=2,3 the remaining cases have deficit at most two.
    assert 2 * (vertices - 5) - 2 * goal == 2
    singleton = [frozenset({i}) for i in range(5)]
    cases = [("all double", ()), ("one zero", (frozenset(),))]
    cases.extend(("one singleton", (s,)) for s in singleton)
    cases.extend(
        ("two singletons", m) for m in combinations_with_replacement(singleton, 2)
    )
    tested, worst = Counter(), Counter()
    for name, masks in cases:
        for counts in compositions(vertices - 5 - len(masks), 5):
            skips = [()]
            if name == "one zero" and n == 3:
                # If this vertex sees at least eight of the nine doubles,
                # its open-neighborhood cut loses at most 5+2 = 7 edges.
                skips = [
                    pair
                    for pair in combinations_with_replacement(range(5), 2)
                    if all(counts[i] >= pair.count(i) for i in pair)
                ]
            for pair in skips:
                cost = cylinder_bound(counts, masks, pair)
                if cost > goal:
                    raise AssertionError((n, counts, masks, pair, cost))
                tested[name] += 1
                worst[name] = max(worst[name], cost)
    return dict(tested), dict(worst)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in (2, 3):
        print(5 * n, *verify(n))
