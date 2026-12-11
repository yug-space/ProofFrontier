"""Exact finite check in the proof for all R >= 4 with all slopes positive.

Section 4 of README.md proves that a hypothetical period would have R <= 60
and integer slopes in [1, 8]. No third-party dependencies are needed.
"""

from math import gcd


def exclusion_time(r, initial, last_target):
    value = initial  # Input of the update at target m=2.
    product, weight = 1, 0
    for m in range(2, last_target + 1):
        divisor = gcd(m, value)
        if divisor == 1:
            value += m + r
            weight += product
        else:
            value //= divisor
            product *= divisor
        # The interval (weight/product, (weight+8)/product] contains
        # no integer exactly in this case.
        if weight // product == (weight + 8) // product:
            return m
    return None


def verify():
    worst = (0, 0, 0)
    count = 0
    for r in range(4, 61):
        for initial in (r, r + 2, 2*r, 2*r + 2):
            target = exclusion_time(r, initial, 22)
            if target is None:
                raise RuntimeError(f"Undecided at (R, initial) = ({r}, {initial})")
            worst = max(worst, (target, r, initial))
            count += 1
    print(f"Excluded all {count} candidate seeds for 4 <= R <= 60")
    print("Latest certificate (target, R, initial):", worst)


if __name__ == "__main__":
    verify()
