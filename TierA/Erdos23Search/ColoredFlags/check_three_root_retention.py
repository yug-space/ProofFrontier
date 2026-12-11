"""Rule out the two-parameter Clebsch extension of the published two-root trap."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

COLOR = tuple((831 >> i) & 1 for i in range(16))
EVEN_SUBSETS = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
EDGES = tuple((u, v) for u, v in combinations(range(16), 2)
              if (EVEN_SUBSETS[u] ^ EVEN_SUBSETS[v]).bit_count() == 4)
WITNESSES = (((2, 2, 4), 424), ((2, 5, 6), 5950))


def gain(p, q, roots, switch):
    """Expected change in unordered monochromatic mass, multiplied by 16²."""
    retention = [[F(0) for _ in range(16)] for _ in range(16)]
    for u, v in EDGES:
        retention[u][v] = retention[v][u] = q if COLOR[u] == COLOR[v] else p
    flipped = []
    for v in range(16):
        probability = F(0)
        for bits in range(8):
            if not (switch >> (COLOR[v] + 2 * bits)) & 1:
                continue
            product = F(1)
            for k, root in enumerate(roots):
                rate = retention[v][root]
                product *= rate if bits >> k & 1 else 1 - rate
            probability += product
        flipped.append(probability)
    return sum(retention[u][v] * (1 if COLOR[u] != COLOR[v] else -1) *
               (flipped[u] + flipped[v] - 2 * flipped[u] * flipped[v]) for u, v in EDGES)


def gain_one(p, q):
    return (5*p**4 - 10*p**3 + 4*p**2*q**2 - 8*p**2*q + 11*p**2
            + 3*p*q**3 - 12*p*q**2 + 8*p*q - 2*q**4 + 8*q**3 - 8*q**2)


def gain_two(p, q):
    return 2 * (2*p**3*q - 2*p**2*q**2 + 2*p**2*q - 11*p**2
                + 2*p*q**2 - 7*p*q + 14*p - 2*q**2)


def inverse_at_nodes(degree):
    nodes = [F(i, degree) for i in range(degree + 1)]
    matrix = [[comb(degree, j) * t**j * (1-t)**(degree-j)
               for j in range(degree + 1)] + [F(i == j) for j in range(degree + 1)]
              for i, t in enumerate(nodes)]
    for k in range(degree + 1):
        pivot = next(i for i in range(k, degree + 1) if matrix[i][k])
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        matrix[k] = [entry / matrix[k][k] for entry in matrix[k]]
        for i in range(degree + 1):
            if i != k:
                factor = matrix[i][k]
                matrix[i] = [a - factor*b for a, b in zip(matrix[i], matrix[k])]
    return [row[degree + 1:] for row in matrix]


def coefficients(polynomial, p0, p1, dp, dq):
    pinv, qinv = inverse_at_nodes(dp), inverse_at_nodes(dq)
    values = [[polynomial(p0 + (p1-p0)*F(i, dp), F(64, 75) + F(11, 75)*F(j, dq))
               for j in range(dq + 1)] for i in range(dp + 1)]
    return [[sum(row[i]*col[j]*values[i][j]
                 for i in range(dp + 1) for j in range(dq + 1))
             for col in qinv] for row in pinv]


def verify():
    assert len(EDGES) == 40
    assert sum(COLOR[u] == COLOR[v] for u, v in EDGES) == 12
    assert F(1243, 5000) * 128 > 12 + 28 * F(7, 10)
    assert F(1, 25) * 256 / 12 == F(64, 75)
    examples = [(gain_one, F(7, 10), F(19, 20), 4, 4, F(-533867987, 8100000000)),
                (gain_two, F(19, 20), F(1), 3, 2, F(-514369, 375000))]
    for (roots, switch), (poly, lo, hi, dp, dq, expected) in zip(WITNESSES, examples):
        # Each endpoint profile has degree at most three. The direct gain has
        # degree at most seven in each variable, so this tensor grid determines it.
        for i in range(8):
            for j in range(8):
                p, q = lo + (hi - lo)*F(i, 7), F(64, 75) + F(11, 75)*F(j, 7)
                assert gain(p, q, roots, switch) == poly(p, q)
        maximum = max(max(row) for row in coefficients(poly, lo, hi, dp, dq))
        assert maximum == expected and maximum < 0
        print(f"Roots {roots}, mask {switch}, crossing retention [{lo}, {hi}], "
              f"upper bound for scaled gain {maximum}.")


if __name__ == "__main__":
    verify()
