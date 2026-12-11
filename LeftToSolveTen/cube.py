"""Integer cubes with line sums 0,...,3n²-1. No third-party dependencies."""

from itertools import product


def square(n, i, j):
    """A normal semimagic square on 0,...,n²-1 for n >= 3."""
    if n % 2:
        return n * ((i + j) % n) + (i + 2 * j) % n
    if n % 4 == 0:
        a = n * i + j
        return n * n - 1 - a if i % 4 in (j % 4, 3 - j % 4) else a
    m = n // 2
    k = m // 2
    bottom = i >= m
    if j < k or j >= n - (k - 1):
        bottom = not bottom
    block = ((0, 2), (3, 1))[bottom][j >= m]
    return square(m, i % m, j % m) + block * m * m


def digit(n, r, axis):
    if n % 2 and r < 3:
        return (r + axis) % 3
    return axis if r % 2 else 2 - axis


def construct(n):
    """Return a function computing one cell in O(1) arithmetic operations."""
    if n < 2:
        raise ValueError("Order one has three identical line sums")
    if n == 2:
        seed = (((0, 4), (0, 6)), ((1, 4), (2, 5)))
        return lambda i, j, k: seed[i][j][k]

    def face(axis, u, v):
        return square(n, u, v) + n * n * digit(n, (u + v) % n, axis)

    row = n * (3 * n * n - 1) // 2

    def cell(i, j, k):
        return ((i == 0) * face(0, j, k)
                + (j == 0) * face(1, i, k)
                + (k == 0) * face(2, i, j)
                - row * ((i == j == 0) + (i == k == 0) + (j == k == 0))
                + n * row * (i == j == k == 0))

    return cell


def check(n):
    cell = construct(n)
    sums = [[0] * (n * n) for _ in range(3)]
    for i, j, k in product(range(n), repeat=3):
        value = cell(i, j, k)
        sums[0][n * j + k] += value
        sums[1][n * i + k] += value
        sums[2][n * i + j] += value
    if sorted(sums[0] + sums[1] + sums[2]) != list(range(3 * n * n)):
        raise ValueError(f"Failed at n={n}")


if __name__ == "__main__":
    for order in range(2, 51):
        check(order)
    print("Every axis-parallel line checked for each order from 2 to 50.")
