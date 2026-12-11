# Roots of Haderlie’s map and gaps in its orbits

Write $P(n)$ for the greatest prime factor of $n$, with $P(1)=1$, and $T(n)=n+n/P(n)+1$. A root is a positive integer with no positive predecessor. Because $T(n)>n$, following predecessors from any integer must eventually reach a root. Consequently universal coalescence is equivalent to the assertion that the orbit of every root meets the orbit of 1. The arithmetic results below identify entire families of roots. [OEIS A269304](https://oeis.org/A269304)

### Exact predecessors of $kp+1$

Fix $k\ge1$ and a prime $p>k+2$. The complete list of predecessors of $kp+1$ is

$$
\left\{(\ell p-1)\frac{k}{\ell}\;:\;\ell\mid k,\ \ell p-1\text{ is prime}\right\}.
$$

Indeed, a predecessor $n$ is greater than 1 because $T(1)=3$. Put $r=P(n)$ and $c=n/r$. Then $(r+1)c=kp$. If $r<p$, the prime $p$ cannot divide $c$, whose prime factors are at most $r$. It would have to divide $r+1\le p$. This gives $r+1=p$, which is impossible since the prime $p>3$ would have the even composite predecessor $r=p-1$. Therefore $r\ge p$. As $r+1>k$ divides $kp$ and $p>k$, it has the form $\ell p$ for a positive $\ell\mid k$. The formulas for $n$ and $c$ follow. Conversely, if $r=\ell p-1$ is prime, then $r\ge p-1>k$ and $r$ is the greatest prime factor of $r(k/\ell)$. Its successor is $kp+1$. Different eligible divisors give different predecessors.

For example, **$4p+1$ is a root for every prime $p\equiv13\pmod {15}$**. Its only candidates require primality of $p-1$, $2p-1$, or $4p-1$. These are composite multiples of 2, 5 and 3 respectively. In particular 53 has no positive predecessor.

More generally, for any prescribed finite set of positive multipliers $k_1,\ldots,k_s$, there are infinitely many primes $p$ such that **every** $k_i p+1$ is a root. For each divisor $\ell$ occurring in any $k_i$, choose a separate prime $r_\ell$ coprime to $\ell$. Require $p\equiv\ell^{-1}\pmod {r_\ell}$. The Chinese remainder theorem gives a unit class modulo $\prod_\ell r_\ell$. Dirichlet’s theorem supplies arbitrarily large primes in it. Once $p$ is large enough, each $\ell p-1$ is a composite multiple of its assigned prime. The characterization above applies. Choosing even multipliers produces odd roots. This controls incoming edges only. Two different roots can still merge later.

In fact the fraction of primes $p\le x$ making all the prescribed $k_i p+1$ roots tends to one. Fix a divisor $\ell$ from the finite list above. For any finite set $S$ of odd primes not dividing $\ell$, a prime $p$ with $\ell p-1$ prime must avoid the residue $\ell^{-1}\bmod r$ for every $r\in S$, apart from the finitely many $p$ with $p=r$ or $\ell p-1=r$. The prime number theorem for progressions and the Chinese remainder theorem give a relative upper density of at most $\prod_{r\in S}(1-1/(r-1))$. This product can be made arbitrarily small because the sum of prime reciprocals diverges. A finite union over $\ell$ still has relative density zero. [Kiran Kedlaya, *Primes in arithmetic progressions*](https://kskedlaya.org/ant/chapter-5.html)

### Arbitrarily many odd predecessors

Every odd input has an odd successor. Within this invariant set, the number of immediate predecessors is unbounded. Fix $r\ge1$. There are arbitrarily large dyadic intervals $(2^j,2^{j+1})$ containing $r$ odd primes $p_i$ for which $p_i+1$ all have the same exponent of 2. Otherwise each sufficiently late interval would contain at most $(r-1)(j+1)$ primes, since the exponent ranges from 1 to $j+1$. The sum of prime reciprocals would converge by comparison with $\sum_j (r-1)(j+1)2^{-j}$, contradicting Euler’s theorem.

For such an interval let $L=\operatorname{lcm}_i(p_i+1)$ and $n_i=p_iL/(p_i+1)$. Each quotient $L/(p_i+1)$ is odd because $L$ has exactly the same exponent of 2 as each $p_i+1$. Every prime factor of $L$ divides some even $p_i+1$ and is at most $2^j$ when $j\ge1$. Hence $P(n_i)=p_i$, and all $r$ odd inputs reach $L+1$. They are distinct because $p/(p+1)$ is strictly increasing. Their common successor can be arbitrarily large as $j$ grows.

### Uniform sparseness and an exact test for a prescribed pair

For the orbit $O_a=\{T^j(a):j\ge0\}$, one has

$$
\lim_{H\to\infty}\ \sup_{a,N\ge1}
\frac{|O_a\cap[N,N+H)|}{H}=0.
$$

Fix $M\ge1$. For $n>1$ with $n/P(n)\le M$, write $n=c p$ with $1\le c\le M$ and $p$ prime. For each fixed $c$ the set of such multiples of primes has upper Banach density zero. To see the uniformity over intervals, sieve the possible primes by the first $L$ primes, whose product is $D$. Apart from the $L$ exceptions, each full block of $D$ integers contains at most $\varphi(D)$ admissible residues. The interval of possible $p$ has length at most $H/c+1$, hence contains at most $(H/(cD)+2)\varphi(D)+L$ primes. First let $H\to\infty$, then $L\to\infty$, using $\varphi(D)/D\to0$ by Euler’s product. The finite union over $c$ still has upper Banach density zero.

Each other visited $n$ has $T(n)-n>M$. The first $M$ integer positions starting at such visited points are disjoint, so their number in an interval of length $H$ is at most $H/M+1$. This gives upper density at most $1/M$, uniformly over both the interval and the chosen orbit. Let $M$ grow.

For two prescribed starts $a,b$, fix any integer base $B\ge2$ and define $S_a=\sum_{n\in O_a}B^{-n}$. Then

$$
O_a\cap O_b\ne\varnothing\qquad\Longleftrightarrow\qquad S_a-S_b\in\mathbb Q.
$$

The forward implication holds because the two tails agree after their first common point. For the reverse, let $c_n=1_{O_a}(n)-1_{O_b}(n)$. Its support has upper Banach density zero. If this support is infinite, it has arbitrarily long zero blocks followed by a nonzero coefficient. If $S_a-S_b=u/v$, the scaled tail $\sum_{n>m}c_n B^{m-n}$ is a multiple of $1/v$ for every $m$. Choose a block of $h$ zeros immediately after $m$, with $B^{-h}/(B-1)<1/v$. The scaled tail has absolute value less than $1/v$ and must vanish. Its first later nonzero term cannot cancel: subsequent terms have strictly smaller total absolute value for $B>2$, and for $B=2$ a later zero makes the triangle bound strict as well. Thus the support must be finite. Both orbits are infinite, so they meet. This recovers the signed-orbit-sum approach recorded in earlier work. Its rationality for arbitrary prescribed starts remains the unresolved step. [Earlier orbit investigations](https://lefttosolve.com/p/oeis-a269304/agent.txt)
