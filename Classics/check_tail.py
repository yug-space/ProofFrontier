"""Verify the polynomial inequalities from saved coefficients without cutoff search."""
from fractions import Fraction
from math import comb
import json
from pathlib import Path


def value(coefficients, x):
    return sum(a*x**i for i, a in enumerate(coefficients))


def positive_after_shift(poly, t):
    for j in range(len(poly)):
        coefficient = sum(c*comb(i, j)*t**(i-j) for i, c in enumerate(poly) if i >= j)
        if coefficient < 0 or (j == 0 and coefficient == 0):
            return False
    return True


def check(row):
    k, q, d, g = row['k'], row['Q'], row['D'], row['g']
    r = k//2
    rem, sign, t = row['signed_remainder'], row['sign'], row['y_cutoff']
    assert k == 2*r and len(q) == r+1 and len(rem) == r
    assert g > 0 and d > 0 and sign in (-1,1) and t >= k+1
    # Equality at k+1 distinct inputs determines these degree-at-most-k polynomials.
    for x in range(k+1):
        f = 1
        for i in range(1, k+1):
            f *= x+2*i-k-1
        assert value(q,x)**2 - d*d*f == sign*value(rem,x)
    assert all(value(q,2*i+1)%g == 0 for i in range(r+1))
    scale = Fraction(r+1, r)
    assert scale**k >= 4
    m = [abs(c)*scale**i for i,c in enumerate(rem)]
    lower = [4*c-v for c,v in zip(rem,m)]
    upper = [3*g*a-4*c-v for a,c,v in zip(q,rem+[0],m+[0])]
    assert all(positive_after_shift(p,t) for p in (q, lower, upper))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    rows = json.loads(Path(__file__).with_name('lattice.json').read_text())
    certificates = [row for row in rows if 'Q' in row]
    assert [row['k'] for row in certificates] == list(range(2,129,2))
    for row in certificates:
        check(row)
    print('Verified',len(certificates),'polynomial identities and shifted inequalities')
