"""Exact independent-face primal and dual on the 17-vertex binary-moment obstruction."""
from fractions import Fraction
from itertools import combinations

from binary_moment_obstruction import NEIGHBOURS, SIZES


def rank(rows):
    matrix = [[Fraction(v) for v in row] for row in rows]
    pivot = 0
    for col in range(len(matrix[0])):
        found = next((r for r in range(pivot, len(matrix)) if matrix[r][col]), None)
        if found is None:
            continue
        matrix[pivot], matrix[found] = matrix[found], matrix[pivot]
        leading = matrix[pivot][col]
        matrix[pivot] = [v / leading for v in matrix[pivot]]
        for r in range(pivot + 1, len(matrix)):
            coeff = matrix[r][col]
            matrix[r] = [a - coeff*b for a, b in zip(matrix[r], matrix[pivot])]
        pivot += 1
    return pivot


def main():
    face = (1, 3, 4, 11, 15)
    rest = tuple(i for i in range(17) if i not in face)
    assert all(not (NEIGHBOURS[i] >> j & 1) for i, j in combinations(face, 2))
    total = sum(SIZES[i] for i in face)
    weights = (127, 29, 4, 71, 0)  # scale the movable masses by eleven
    assert sum(weights) == 11 * total and sum(SIZES) == 85
    edges = [(i, j) for i, j in combinations(range(len(rest)), 2)
             if NEIGHBOURS[rest[i]] >> rest[j] & 1]
    rows = {}
    for mask in range(1 << (len(rest) - 1)):
        outside = sum(SIZES[rest[i]] * SIZES[rest[j]] for i, j in edges
                      if (mask >> i ^ mask >> j) & 1 == 0)
        slopes = []
        for i in face:
            sides = [0, 0]
            for j, v in enumerate(rest):
                if NEIGHBOURS[i] >> v & 1:
                    sides[mask >> j & 1] += SIZES[v]
            slopes.append(min(sides))
        rows[mask] = (outside, slopes)
    # Each row is the best independent extension of a fixed outside cut. Its
    # intercept and slopes are valid on the entire nonnegative simplex.
    def opt(masses, denominator):
        costs = {m: c*denominator + sum(v*a for v, a in zip(masses, slopes))
                 for m, (c, slopes) in rows.items()}
        least = min(costs.values())
        return Fraction(least, denominator), [m for m in rows if costs[m] == least]

    start, before = opt([SIZES[i] for i in face], 1)
    end, after = opt(weights, 11)
    assert start == 165 and end == Fraction(2351, 11)
    assert len(before) == 1
    positive = [i for i, v in enumerate(weights) if v]
    dim = rank([[1] * len(positive)] + [[rows[m][1][i] for i in positive] for m in after])
    assert dim == len(positive)
    # Averaging these four affine rows bounds the minimum everywhere on this slice.
    dual = {1264: 48, 1514: 25, 1633: 10, 2026: 5}  # common denominator 88
    assert sum(dual.values()) == 88 and set(dual) <= set(after)
    intercept = sum(v * rows[m][0] for m, v in dual.items())
    gradient = [sum(v * rows[m][1][i] for m, v in dual.items()) for i in range(len(face))]
    assert all(gradient[i] == max(gradient) for i in positive)
    assert Fraction(intercept + total * max(gradient), 88) == end
    print(f"Initial loss {start}, face optimum {end}, conjecture target {Fraction(85**2,25)}.")
    print(f"Tight outside cuts {len(before)} → {len(after)}. Positive-coordinate rank {dim}.")
    print(f"Full cut floor / total mass squared = {end/85**2}.")


if __name__ == "__main__":
    main()
