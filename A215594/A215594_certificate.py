"""Exact polynomial-positivity certificates for the four formulas in OEIS A215594.

Run with Python 3. See README.md for why the finite list of integer differences
certifies a continued-fraction prefix for every integer in its parameter range.
"""

from math import comb


def digits(m, branch):
    prefix = [
        0, 1, m - 1, 2, 2*m**2 - 1, 1, 1, m - 1, 4*m + 2, m - 1, 2,
        2*(m**2 + m), 2*(8*m**3 - 8*m**2 + 6*m - 3),
    ]
    if branch == "odd":
        prefix.extend([(m - 1)//2, 1, 1, 1])
    elif branch == "even":
        prefix.extend([m//2, 7, 1, m//2 - 2])
    return prefix


def endpoints(partial_quotients):
    p_old, p, q_old, q = 0, 1, 1, 0
    for a in partial_quotients:
        p_old, p = p, a*p + p_old
        q_old, q = q, a*q + q_old
    # Both terminal indices used here (12 and 16) are even.
    return (p, q), (p + p_old, q + q_old)


def truncated_series(v):
    # Scale the theta sums by v**55. The first missing exponent is 55.
    numerator = denominator = v**55
    for k in range(1, 5):
        low = (5*k*k - 3*k)//2
        high = (5*k*k + 3*k)//2
        weight = v**(55 - low) + v**(55 - high)
        numerator += (-1)**k * weight
        denominator += weight
    return numerator, denominator


def margin(t, offset, stride, branch, side):
    m = offset + stride*t
    (p, q) = endpoints(digits(m, branch))[side]
    numerator, denominator = truncated_series(2*m)
    oriented_difference = (1 if side == 0 else -1)*(q*numerator - p*denominator)
    return oriented_difference - 2*(p + q)


def newton_coefficients(values):
    coefficients = []
    while values:
        coefficients.append(values[0])
        values = [right - left for left, right in zip(values, values[1:])]
    return coefficients


def verify():
    for branch, offset, stride in [("short", 2, 1), ("odd", 5, 2), ("even", 6, 2)]:
        for side in range(2):
            # The products making up p and q have degree at most 14.
            # The scaled theta truncations have degree 55.
            degree_bound = 69
            values = [margin(t, offset, stride, branch, side) for t in range(degree_bound + 1)]
            coefficients = newton_coefficients(values)
            assert coefficients[0] > 0 and min(coefficients) >= 0
            degree = max(i for i, value in enumerate(coefficients) if value)
            # Independent evaluation away from all the interpolation nodes.
            assert sum(c*comb(100, i) for i, c in enumerate(coefficients)) == margin(
                100, offset, stride, branch, side
            )
            print(f"{branch:5} {('lower', 'upper')[side]}  degree={degree}  constant={coefficients[0]}")


if __name__ == "__main__":
    verify()
