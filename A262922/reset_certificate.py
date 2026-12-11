"""Exclude reset cycles when every slope denominator divides the given modulus.

The default modulus 60 covers all reset denominators up to six. See reset_cycles.md for the
finite ranges and the behavior of a proportional reset at small target times.
"""

import argparse
from math import gcd


def last_failure(r, initial, modulus, limit):
    """Propagate intervals of candidate slopes at a common value exactly."""
    cap = 8 * modulus
    pending = [(2, initial, 0, cap)]
    latest = 0
    while pending:
        m, value, low, high = pending.pop()
        if m > limit:
            raise RuntimeError(f"undecided R={r} initial={initial} target={m} "
                               f"value={value} scaled slopes=[{low}, {high}]")
        latest = max(latest, m)

        # At most one scaled slope in this interval makes the chart proportional.
        reset_slope, remainder = divmod(value * modulus, m)
        if remainder == 0 and low <= reset_slope <= high:
            numerator = reset_slope // gcd(reset_slope, modulus)
            pending.append((m+1, numerator, 0, 0))
            ordinary = [(low, reset_slope-1), (reset_slope+1, high)]
        else:
            ordinary = [(low, high)]

        divisor = gcd(value, m)
        for left, right in ordinary:
            if left > right:
                continue
            if divisor == 1:
                next_low = left + modulus
                next_high = min(right + modulus, cap)
                next_value = value + m + r
            else:
                # Integral multiples of divisor in [left,right] produce exactly
                # the consecutive quotients ceil(left/divisor)..floor(right/divisor).
                next_low = (left + divisor - 1) // divisor
                next_high = right // divisor
                next_value = value // divisor
            if next_low <= next_high:
                pending.append((m+1, next_value, next_low, next_high))
    return latest


def inputs(r, modulus):
    # At time 0, a regular phase produces ±1 or R ± 1. A reset produces
    # its reduced slope numerator, at most 8*modulus. At time 1, a
    # regular phase adds R+1; a reset there has integral slope ≤8.
    return sorted({r, r+2, 2*r, 2*r+2} | set(range(1, 9)) |
                  set(range(r+2, r+8*modulus+2)))


def verify(modulus, limit):
    count, worst = 0, (0, 0, 0)
    for r in range(4, 52 * modulus + 1):
        for value in inputs(r, modulus):
            m = last_failure(r, value, modulus, limit)
            worst = max(worst, (m, r, value))
            count += 8 * modulus + 1
    print(f"Excluded all {count} candidate traces on the 1/{modulus} slope grid.")
    print("Latest rejection (target, R, input):", worst)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", nargs="?", type=int, default=60)
    parser.add_argument("--last-target", type=int, default=514)
    args = parser.parse_args()
    if args.modulus <= 0 or args.last_target < 2:
        parser.error("the modulus must be positive and last-target must be at least 2")
    verify(args.modulus, args.last_target)
