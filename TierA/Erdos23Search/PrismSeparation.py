"""Verify a smallest separation between balanced prism trees and ordered 3-colorings."""

from collections import Counter
from itertools import combinations, product

RECORD = "J?`F?|wlF_?"
ROOT_LABELS = (0, 0, 2, 2, 1, 1, 0, 1, 2, 2, 0)
# Labels on vertices outside a node play no role.
CYCLE_LABELS = (0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1)
ZERO = (0,) * 11


def graph():
    n = ord(RECORD[0]) - 63
    bits = "".join(f"{ord(c) - 63:06b}" for c in RECORD[1:])
    pairs = [(i, j) for j in range(n) for i in range(j)]
    edges = {e for e, b in zip(pairs, bits) if b == "1"}
    assert not any(int(x) for x in bits[len(pairs) :])
    return list(range(n)), edges


def check_split(shores, labels, edges):
    A, B = map(set, shores)
    assert A and B and A.isdisjoint(B) and abs(len(A) - len(B)) <= 1
    for i, j in edges:
        if i in A | B and j in A | B:
            assert ((i in A) == (j in A)) == (labels[i] != labels[j])


def verify_tree(V, edges):
    left = {0, 1, 4, 5, 8, 9}
    right = set(V) - left
    splits = [
        (left, right, ROOT_LABELS),
        ({0, 5, 8}, {1, 4, 9}, ZERO),
        ({3, 7}, {2, 6, 10}, CYCLE_LABELS),
        ({3}, {7}, ZERO),
        ({2}, {6, 10}, ZERO),
    ]
    pending = {frozenset(V)}
    for a, b, labels in splits:
        pending.remove(frozenset(a | b))
        check_split((a, b), labels, edges)
        pending.update((frozenset(a), frozenset(b)))
    assert all(not ({i, j} <= leaf) for leaf in pending for i, j in edges)
    return len(splits), len(pending)


def directed_cycles(colors, edges):
    reach = [set() for _ in colors]
    for i, j in edges:
        if (colors[j] - colors[i]) % 3 == 1:
            reach[i].add(j)
        else:
            reach[j].add(i)
    for via in range(len(colors)):
        for row in reach:
            if via in row:
                row.update(reach[via])
    return sum(v in row for v, row in enumerate(reach))


def main():
    v, edges = graph()
    assert len(v) == 11 and len(edges) == 21
    adj = [{j for j in v if tuple(sorted((i, j))) in edges} for i in v]
    assert len({frozenset(row) for row in adj}) == len(v)
    for i, j in combinations(v, 2):
        if (i, j) in edges:
            assert adj[i].isdisjoint(adj[j])
        else:
            assert adj[i] & adj[j]
    nodes, leaves = verify_tree(v, edges)
    counts = Counter()
    for colors in product(range(3), repeat=len(v)):
        if all(colors[i] != colors[j] for i, j in edges):
            counts[directed_cycles(colors, edges)] += 1
    assert counts == {6: 36}
    print(
        f"{len(v)} vertices, {len(edges)} edges, maximal triangle-free; {nodes} balanced splits, {leaves} edgeless leaves."
    )
    print(
        "All 177147 labeled colorings tested; the 36 proper colorings each have six vertices on directed cycles."
    )


if __name__ == "__main__":
    main()
