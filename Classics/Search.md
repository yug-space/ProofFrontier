# Testing the quotient 4 in Erdős #686

A proof of impossibility for the single integer 4 would disprove the entire conjecture. A witness for 4 would settle only that instance. [Question](https://www.erdosproblems.com/686) · [Known results and special cases](Ratio.md) · [Exact search](lattice.py) · [Certificates](lattice.json)

## Coverage

The variable $n$ is the nonnegative integer **before** the first factor. We require $m\ge n+k$, $k\ge2$. The target is
$$\prod_{i=1}^{k}(m+i)=4\prod_{i=1}^{k}(n+i).$$

**Result.** No witness for quotient 4 was found among 1,093,619 candidate pairs after the strip, parity and separation filters. Combining the search with the bounds below excludes the following regions.

| Length $k$ | Excluded values of $n$ |
|---|---|
| Even, $2\le k\le128$ | Every nonnegative integer |
| Odd, $3\le k\le127$ | $0\le n<10^{40}$ |
| Any length $k\ge2$ | $0\le n<10^6$ |

A possible example must have either an odd length at most 127 and $n\ge10^{40}$ or a length at least 129 and $n\ge10^6$. No conclusion of impossibility follows for those regions.

The handwritten reductions below and exact integer computations are separate from the [Lean proof for length six](Six.lean). The search uses Python 3.10 or later. Run `python3 -B Classics/verify.py --search --skip-lean` to compare a fresh run to the recorded results. The [independent tail check](check_tail.py) verifies the polynomial identities by interpolation and all shifted coefficients directly. Each record gives an exclusive cutoff in the centered coordinate $y$. An even-length record with a polynomial certificate also covers the entire tail. The empty witness lists describe excluded regions only.

## First reduction to a narrow strip

Set $x=2m+k+1$, $y=2n+k+1$, $A=k-1$, $\lambda=4^{1/k}$. For $F(z)=\prod_{i=1}^k(z+2i-k-1)$, we have $F(x)=4F(y)$. Pair opposite offsets. Each pair gives a factor $z^2-a^2$ with $1\le a\le A$ and there is a central factor $z$ for odd length. The pair ratios increase with $a^2$. Therefore
$$
(x/y)^k<4\le ((x^2-A^2)/(y^2-A^2))^{k/2}.
$$
The binomial expansion gives $(1+2/k)^k\ge4$ for $k\ge2$. Thus $y>k^2$ follows from $x-y\ge2k$ and $x/y<\lambda\le1+2/k$. Subtracting squares gives
$$
0<\lambda y-x\le\frac{(\lambda^2-1)A^2}{\lambda y+x}
<\frac{2k}{y}.
$$
In particular **every length** for $0\le n<10^6$ can be tested by stopping at 1416, since $k^2-k-1<2n$ is necessary.

On each band $B\le y<2B$ let $D=B^2$ and $p=\lfloor D\lambda\rfloor$. Any candidate has
$$-2B\le z=py-Dx\le2kB.$$
The pair $(y,z)$ belongs to the integer lattice with basis $(1,p),(0,D)$. Exact Gauss reduction uses swaps, sign changes and integer shears. If the resulting basis is $(a,b),(c,e)$ with determinant $D$, the second coefficient is $(az-by)/D$. Its bounds come from the four corners of the rectangle. Intersecting the two coordinate intervals for the first coefficient enumerates all remaining points. The code checks parity, separation, the necessary 2-adic valuation by Legendre's formula and finally both products as integers. Decimal arithmetic proposes a root which must pass two exact integer inequalities. The largest band denominator is an integer multiple of each smaller one, so floor division recovers every smaller root.

## A finite certificate for any fixed even length

Write $k=2r$. Match the leading $r+1$ coefficients of $F$ to a monic rational polynomial square by descending powers, then clear denominators. This yields $Q\in\mathbb Z[z]$, $d>0$, $R=\pm(Q^2-d^2 F)$ with positive leading coefficient and degree at most $r-1$. It cannot be zero since $F$ has simple roots. Let $g$ be the gcd of $Q(1), Q(3),\ldots,Q(2r+1)$. The integer finite-difference expansion of $Q(2j+1)$ in the binomial basis shows that $g$ divides every odd-input value. Both $x$ and $y$ are odd here.

Write $R(z)=\sum_i R_i z^i$ and $M(y)=\sum_i |R_i|(1+1/r)^i y^i$. Since $x/y<1+1/r$, $|R(x)|\le M(y)$. The program finds an integer cutoff $T$ such that the following three polynomials have positive constants and nonnegative coefficients after shifting $y=T+t$.
$$
Q(y),\quad 4R(y)-M(y),\quad 3gQ(y)-4R(y)-M(y).
$$
Such a shift always exists. The leading coefficient of the second polynomial is positive since $(1+1/r)^{r-1}<4$, and the other two have degree $r$ with positive leading coefficient. The first shifted polynomial also gives $Q(x)\ge Q(y)>0$.

For a solution above the cutoff these bounds imply
$$
0<|4Q(y)^2-Q(x)^2|=4R(y)-R(x)<3gQ(y)\le g(2Q(y)+Q(x)).
$$
Thus $0<|2Q(y)-Q(x)|<g$, impossible. This leaves a finite interval for each even length. The argument supplies no uniform upper bound on the length.

The [polynomial generator](even.py) also includes an independent binary search for short prefixes. Its standalone [output](even.json) covers fewer lengths than the lattice search. A tail-only record in that smaller check leaves the prefix to the lattice enumeration.
