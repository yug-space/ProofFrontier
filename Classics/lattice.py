"""Enumerate the thin rational approximation strip forced by a fourfold quotient."""
from math import prod, isqrt
from decimal import Decimal, localcontext
from pathlib import Path
import json
from even import certificate


def floor_root(k, d):
    """Largest p with p^k <= 4 d^k."""
    target = 4*d**k
    # Decimal only proposes a value. Two exact inequalities certify it.
    with localcontext() as ctx:
        ctx.prec = d.bit_length()//3 + 16
        guess = int(Decimal(d) * 4 ** (Decimal(1)/k))
    if guess**k <= target < (guess+1)**k:
        return guess
    a, b = d, 2*d+1
    while b-a > 1:
        mid = (a+b)//2
        if mid**k <= target:
            a = mid
        else:
            b = mid
    return a


def ceil_div(a, b):
    return -((-a)//b)


def reduced(p, d):
    # Unimodular changes preserve the lattice, including orientation up to sign.
    a, b, c, e = 1, p, 0, d
    while True:
        norm = a*a+b*b
        q = (2*(a*c+b*e)+norm)//(2*norm)
        c, e = c-q*a, e-q*b
        if c*c+e*e >= norm:
            break
        a, b, c, e = c, e, a, b
    if a*e-b*c < 0:
        c, e = -c, -e
    assert a*e-b*c == d
    return a, b, c, e


def strip(k, start, end, approx=None):
    # Integer candidates (y, x) in the necessary parallelogram for one band.
    d = start*start
    p = floor_root(k, d) if approx is None else approx
    a, b, c, e = reduced(p, d)
    intervals = [(start, end-1), (-2*start, 2*k*start)]
    # j = (a*z-b*y)/d for (y,z) = i*(a,b)+j*(c,e).
    corners = [a*z-b*y for y in intervals[0] for z in intervals[1]]
    for j in range(ceil_div(min(corners), d), max(corners)//d+1):
        bounds = []
        for h, offset, (lo, hi) in zip((a,b), (j*c,j*e), intervals):
            if h > 0:
                bounds.append((ceil_div(lo-offset, h), (hi-offset)//h))
            elif h < 0:
                bounds.append((ceil_div(hi-offset, h), (lo-offset)//h))
            elif not lo <= offset <= hi:
                break
        else:
            for i in range(max(t[0] for t in bounds), min(t[1] for t in bounds)+1):
                y, z = i*a+j*c, i*b+j*e
                assert (p*y-z) % d == 0
                yield y, (p*y-z)//d


def check(k, end):
    count = 0
    first = k*k+1
    hits = []
    if first >= end:
        return count, hits
    # One verified root suffices. The band denominators divide the largest one.
    last = first << (((end-1)//first).bit_length()-1)
    numerator = floor_root(k, last*last)
    while first < end:
        p = numerator // ((last//first)**2)
        for y, x in strip(k, first, min(2*first, end), p):
            if (y-k-1)%2 or (x-y)%2 or x-y < 2*k:
                continue
            count += 1
            m, n = (x-k-1)//2, (y-k-1)//2
            # Legendre: v2(P_k(t)) = k+s2(t)-s2(t+k).
            if m.bit_count()-(m+k).bit_count() != 2+n.bit_count()-(n+k).bit_count():
                continue
            if prod(range(m+1,m+k+1)) == 4*prod(range(n+1,n+k+1)):
                hits.append([n, m])
        first *= 2
    return count, hits


def self_test():
    for k in range(2, 20):
        for start in (k+1, 41, 128):
            d = start**2
            p = floor_root(k, d)
            expected = {(y,x) for y in range(start, 2*start)
                        for x in range((p*y-2*k*start)//d-1, (p*y+2*start)//d+2)
                        if -2*start <= p*y-x*d <= 2*k*start}
            assert set(strip(k, start, 2*start)) == expected


def run(max_length, all_n=10**6):
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    self_test()
    results = []
    for k in range(2, max(max_length, isqrt(2*all_n)+2)+1):
        if k > max_length:
            row = {'k': k, 'y_cutoff': 2*all_n+k+1}
        elif k % 2 == 0:
            row = certificate(k)
        else:
            row = {'k': k, 'y_cutoff': 2*10**40+k+1}
        count, hits = check(k, row['y_cutoff'])
        row.update(checked_pairs=count, witnesses=hits)
        results.append(row)
        if hits:
            raise ValueError(row)
    return results


if __name__ == '__main__':
    rows = run(128)
    print(len(rows), 'lengths,', sum(row['checked_pairs'] for row in rows), 'candidate pairs')
    Path(__file__).with_name('lattice.json').write_text(json.dumps(rows, indent=2)+'\n')
