"""Replay the unbounded family in PrismFamily.md, using only the Python standard library."""

from fractions import Fraction
from itertools import product

from PrismSeparation import check_split, graph, verify_tree


def class_masks(colors):
    return tuple(sum(1 << i for i, color in enumerate(colors) if color == j) for j in range(3))


def join(left, right, c, d):
    """Join all equal-labelled pairs across two disjoint shores."""
    offset = len(left)
    classes = class_masks(c)
    others = class_masks(d)
    return [row | (others[color] << offset) for row, color in zip(left, c, strict=True)] + [
        (row << offset) | classes[color] for row, color in zip(right, d, strict=True)
    ]


def maximal_triangle_free(rows):
    for i, neighbors in enumerate(rows):
        assert neighbors < (1 << len(rows)) and not (neighbors >> i & 1)
        for j in range(i):
            adjacent = neighbors >> j & 1
            assert adjacent == (rows[j] >> i & 1)
            assert bool(neighbors & rows[j]) != bool(adjacent)


def check_four_color_split():
    """The Mycielskian of the five-cycle has a four-label split into bipartite parts."""
    cycle = [(i, (i + 1) % 5) for i in range(5)]
    edges = cycle + [(i, j + 5) for i, j in cycle] + [(i + 5, j) for i, j in cycle]
    edges += [(i + 5, 10) for i in range(5)]
    left = {0, 5, 6, 9, 10}
    right = set(range(11)) - left
    labels = (1, 1, 0, 2, 1, 1, 0, 3, 3, 2, 3)
    check_split((left, right), labels, edges)
    assert not any(all(c[i] != c[j] for i, j in edges) for c in product(range(3), repeat=11))
    for shore in (left, right):
        inside = [(i, j) for i, j in edges if i in shore and j in shore]
        assert any(all((mask >> i ^ mask >> j) & 1 for i, j in inside) for mask in range(1 << 11))
    print("Four-label split verified on the 11-vertex, four-chromatic Grötzsch graph.")


def run(rounds=6):
    vertices, edges = graph()
    verify_tree(vertices, edges)
    rows = [0] * len(vertices)
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    colors = (0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1)
    for _ in range(rounds):
        n = len(rows)
        maximal_triangle_free(rows)
        assert len(set(rows)) == n
        masks = class_masks(colors)
        assert all(rows[i] & masks[c] == 0 for i, c in enumerate(colors))
        missing = {(a, b) for i, a in enumerate(colors) for b in range(3) if a != b and not rows[i] & masks[b]}
        assert len(missing) == 1
        a, b = next(iter(missing))
        assert b == (a + 1) % 3
        sizes = [mask.bit_count() for mask in masks]
        assert max(sizes) - min(sizes) == 1
        star = [(1 << n) - 2] + [1] * (n - 1)
        result = join(rows, star, colors, [a] + [b] * (n - 1))
        maximal_triangle_free(result)
        edge_count = sum(row.bit_count() for row in result) // 2
        density = Fraction(2 * edge_count, (2 * n) ** 2)
        assert Fraction(2486, 10000) < density < Fraction(3197, 10000)
        print(f"order {2*n}, edges {edge_count}, density {density}, minimum template order >= {n}")
        rows = join(rows, rows, colors, colors)
        colors = colors + tuple((x + 1) % 3 for x in colors)


if __name__ == "__main__":
    check_four_color_split()
    run()
