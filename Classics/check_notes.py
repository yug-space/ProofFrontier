"""Independent integer checks for numerical examples in the research notes."""
from fractions import Fraction
from math import ceil, factorial, gcd, prod


def defects():
    s = Fraction(1)
    last = 2
    zeros = []
    for n in range(3, 101):
        s += Fraction(1, factorial(n)-1)
        value = ceil(factorial(n)*s)
        if value == n*last:
            zeros.append(n)
        last = value
    assert zeros == [52], zeros


def diagonals():
    m = 3551284569409
    divisors = [5, 7, 37, 1297, 17, 98801]
    assert gcd(m,6) == 1 and 6*prod(divisors) == 16926659444730
    for t in range(16):
        for b in (1, 2):
            assert any(pow(6, 16, p) == 1 and (b*m*6**t+1) % p == 0 for p in divisors)


def first_common(k, end):
    divisors = [0]*(end+1)
    for j in range(1, end+1):
        for x in range(j, end+1, j):
            divisors[x] += 1
    counts = [0]*(end+1)
    for x in range(1, end+1):
        counts[x] += int(x <= k)
        if counts[x] == k:
            return x
        y = x+divisors[x]
        if y <= end:
            counts[y] += counts[x]


def hofstadter():
    q = [0, 1, 1]
    best = (10**6, 0)
    for n in range(3, 10**6+1):
        i, j = n-q[-1], n-q[-2]
        assert 1 <= min(i,j) and max(i,j) < n
        if n > 500000:
            best = min(best, (max(i,j), n))
        q.append(q[i]+q[j])
    missed = sorted(set(range(1,500001)).difference(q))
    assert best == (238664, 503698)
    assert len(missed) == 70357 and missed[:5] == [7,13,15,18,27]
    assert sum(i <= 1000 for i in missed) == 169


def extension():
    n, order = 4700063497, 2493108
    assert pow(2,n,n) == 3 and pow(3,order,n) == 1
    assert order == 2**2 * 3**2 * 23 * 3011
    assert all(pow(3,order//p,n) != 1 for p in (2,3,23,3011))
    assert (10**11-1)//order == 40110
    assert all(pow(2,n,i*order+1) != 3 for i in range(1,40111))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    defects()
    diagonals()
    assert first_common(10**5,104494) == 104494
    assert first_common(10**6,1002242) == 1002242
    hofstadter()
    extension()
    print('Reproduced examples for 68, 203, 414, 422 and 479')
