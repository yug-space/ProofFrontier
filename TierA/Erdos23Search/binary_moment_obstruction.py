"""Exact separator for a proposed extension of the binary cubic cut argument."""

from fractions import Fraction

# A maximal completion of entry Ramsey36_t2 in Xiang's Ramsey catalogue.
NEIGHBOURS = (
    38160,
    5220,
    16538,
    12612,
    8773,
    25346,
    34842,
    35332,
    67625,
    69808,
    75779,
    17856,
    16907,
    33848,
    71716,
    73921,
    50944,
)
SIZES = (1, 5, 4, 5, 1, 5, 3, 8, 8, 8, 8, 3, 4, 2, 7, 7, 6)


def optimum(edges):
    # Complementing a cut lets us fix the last bit.
    best, masks = sum(w for _, _, w in edges) + 1, []
    for side in range(1 << (len(SIZES) - 1)):
        loss = sum(w for i, j, w in edges if (side >> i ^ side >> j) & 1 == 0)
        if loss < best:
            best, masks = loss, [side]
        elif loss == best:
            masks.append(side)
    return best, masks


def main():
    edges = []
    for i, adj in enumerate(NEIGHBOURS):
        assert adj and adj >> i & 1 == 0
        for j in range(i):
            edge = adj >> j & 1
            assert edge == NEIGHBOURS[j] >> i & 1
            if edge:
                assert adj & NEIGHBOURS[j] == 0
                edges.append((i, j, SIZES[i] * SIZES[j]))
            else:
                assert adj & NEIGHBOURS[j]

    n = sum(SIZES)
    m = sum(w for _, _, w in edges)
    lost, [best] = optimum(edges)
    crossing = m - lost
    internal = [(i, j, w) for i, j, w in edges if (best >> i ^ best >> j) & 1 == 0]
    recut, _ = optimum(internal)
    # For any flip pattern X is the signed within-edge sum, and Y the signed
    # crossing-edge sum. Twin rounding gives the same minimum X on the blow-up.
    min_x = 2 * recut - lost
    k = Fraction(n * n, 4)
    target = -lost * crossing**2 - min_x * crossing * (k - crossing)
    assert (n, m, lost, crossing, min_x) == (85, 1016, 165, 851, -145)
    assert target < 0 and 25 * lost < n * n
    assert Fraction(1243, 5000) < Fraction(2 * m, n * n) < Fraction(3197, 10000)
    assert Fraction(crossing, n * n) < Fraction(2397, 20000)
    print(f"Unique optimal cut up to complement: mask {best}, loss {lost}.")
    print(f"Minimum X = {min_x}. Required sum of (X - min X) Y² = {target}.")


if __name__ == "__main__":
    main()
