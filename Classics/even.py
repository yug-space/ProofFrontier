"""Exact polynomial certificates for quotient 4 in Erdos 686. Low coefficients first."""
from fractions import Fraction
from math import comb, gcd, lcm, prod
import json
from pathlib import Path


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i+j] += v*w
    return out


def evaluate(p, x):
    value = 0
    for c in reversed(p):
        value = value*x + c
    return value


def shifted(p, t):
    return [sum(p[i]*comb(i, j)*t**(i-j) for i in range(j, len(p)))
            for j in range(len(p))]


def certificate(k):
    assert k >= 2 and k % 2 == 0
    r = k // 2
    p = [1]
    for odd in range(1, k, 2):
        p = multiply(p, [-odd**2, 0, 1])
    # Match the top r+1 coefficients of P with the square of a monic polynomial.
    q = [Fraction(0)]*r + [Fraction(1)]
    for i in reversed(range(r)):
        q[i] = (p[r+i]-multiply(q, q)[r+i])/2
    d = lcm(*(v.denominator for v in q))
    q = [int(v*d) for v in q]
    g = gcd(*(evaluate(q, 2*i+1) for i in range(r+1)))
    rem = [v-d*d*w for v, w in zip(multiply(q, q), p)]
    assert not any(rem[r:]) and any(rem)
    # Orient the remainder so its leading coefficient is positive.
    sign = 1 if next(v for v in reversed(rem) if v) > 0 else -1
    rem = [v*sign for v in rem[:r]]
    # Bound |R(x)| by M(y) for y < x < (1+1/r)y.
    scale = r**r
    assert (r+1)**(2*r) >= 4*scale**2
    bound = [abs(v)*(r+1)**i*r**(r-i) for i, v in enumerate(rem)]
    lower = [4*scale*v-w for v, w in zip(rem, bound)]
    upper = [3*g*scale*v for v in q]
    for i, v in enumerate(rem):
        upper[i] -= 4*scale*v + bound[i]

    def sufficient(t):
        # A nonnegative Horner prefix at t preserves nonnegative shifted
        # coefficients when multiplying by (t+u) and adding the next constant.
        # Fall back to the exact Taylor coefficients if any prefix is negative.
        for poly in (q, lower, upper):
            value = 0
            fast = True
            for v in reversed(poly):
                value = value*t + v
                fast = fast and value >= 0
            if value <= 0 or (not fast and min(shifted(poly, t)) < 0):
                return False
        return True

    lo, hi = k, k+1
    while not sufficient(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if sufficient(mid):
            hi = mid
        else:
            lo = mid
    assert sufficient(hi)
    return dict(k=k, Q=q, D=d, g=g, signed_remainder=rem, sign=sign,
                y_cutoff=hi, finite_count=(hi-k)//2)


def witness(n, k, target):
    """The product is strictly increasing in m. Test the first m at or above target."""
    lo, hi = n+k, 2*(n+k)
    while lo < hi:
        mid = (lo+hi)//2
        if comb(mid+k, k) < target:
            lo = mid+1
        else:
            hi = mid
    return lo if comb(lo+k, k) == target else None


def run():
    entries = []
    for k in range(2, 33, 2):
        row = certificate(k)
        if row['finite_count'] <= 250000:
            row['witnesses'] = []
            for n in range(row['finite_count']):
                m = witness(n, k, 4*comb(n+k, k))
                if m is not None:
                    row['witnesses'].append([n, m])
            assert not row['witnesses'], row
        entries.append(row)
    return entries


if __name__ == '__main__':
    rows = run()
    for row in rows:
        print(row['k'], row['finite_count'], 'excluded' if 'witnesses' in row else 'tail only')
    Path(__file__).with_name('even.json').write_text(json.dumps(rows, indent=2)+'\n')
