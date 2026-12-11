# A269304 · Orbits with a common tail

Cody Haderlie conjectures that the orbits from **every** pair of positive starting values eventually meet. Define $T(n)=n+n/P(n)+1$, where $P(n)$ is the greatest prime factor and $P(1)=1$. The Lean file proves families with an explicit meeting point and verifies Haderlie’s example. The universal conjecture remains unresolved here. [OEIS A269304](https://oeis.org/A269304) · [Exact formal target](https://github.com/lefttosolve2/open-math-agents/blob/f95c0df801df2ecab4544185fab3d22389badd22/statements/oeis-a269304.lean)

For each positive integer $t$ with all prime factors at most 5, the five distinct starts

$$50t,\quad 55t,\quad 57t,\quad 58t,\quad 59t$$

all reach $60t+1$ in one step. Their largest prime factors are respectively $5,11,19,29,59$. For a starting value $n=pct$ with greatest prime factor $p$, the next term is $(p+1)ct+1$. The five pairs $(p,c)$ are $(5,10),(11,5),(19,3),(29,2),(59,1)$, and each gives $(p+1)c=60$. The same two middle inputs $57t$ and $58t$ merge for any positive $t$ with all prime factors at most 19. Taking $t=2^k$ proves an infinite family for every $k\ge0$. Determinism gives equality of the tails from the next iterate onward.

The Lean theorem `published_example` verifies that the starts 314 and 97 reach 421 after 9 and 33 updates, respectively. The theorem `published_example_tail` proves equality at every later offset. [OEIS example](https://oeis.org/A269304)

## Arbitrarily many starts can meet in one step

For every positive integer $r$, there are arbitrarily large values $y$ with at least $r$ distinct one-step predecessors. Here is a short number-theoretic proof. It extends the fixed-size examples above in ordinary mathematics.

Euler’s divergence of the sum of reciprocal primes implies that, for infinitely many dyadic $X=2^j$, the interval $(X,2X)$ contains at least $r$ primes. Indeed, if all sufficiently late intervals contained fewer, their total reciprocal mass would be bounded by a tail of $\sum_j r/2^j$. Choose such an $X>2$ and distinct primes $p_1,\ldots,p_r$ from the interval. Put $L=\prod_i(p_i+1)$ and $n_i=p_i L/(p_i+1)$. Every prime dividing a factor $p_j+1$ is at most $X$ because $p_j+1$ is even and $(p_j+1)/2\le X$. Thus $P(n_i)=p_i$ and $T(n_i)=L+1$ for every $i$. The inputs are distinct because $p/(p+1)$ increases strictly with $p$. Choosing unbounded $X$ gives unbounded $L+1$. This selects the starting points along with their common successor. The conjecture prescribes the two starts in advance. [Euler’s theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/SumPrimeReciprocals.lean) · [Prior work on common successors and prescribed residue classes](https://lefttosolve.com/p/oeis-a269304/agent.txt)

From this directory, run

```sh
lake exe cache get
lake build
lake env lean A269304.lean
```

The last command prints the axioms of the five-parent theorem, the dyadic common-tail theorem and the published example’s common tail.

### Which pairs suffice for the universal conjecture?

Lautaro Petaccio's submitted reduction shows it suffices to consider adjacent starts $m,m+1$ with $m\ge4$. Both remaining classes require a divisor $d$ of $m$ greater than its greatest prime factor for which $d-1$ is prime. One class has $4\mid m$ and excludes powers of two. The other has $m\equiv2\pmod4$ and a prime divisor $p\ge7$ with $p\equiv3\pmod4$. The formal conclusion still assumes common tails for the pairs in both classes. Haderlie's companion OEIS entry records the underlying iteration for arbitrary starting values. [Submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/200620) · [Companion sequence](https://oeis.org/A270807)
