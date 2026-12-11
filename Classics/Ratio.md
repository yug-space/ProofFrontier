# Erdős #686 and ratios of consecutive products

Erdős asked in 1979 whether every integer $N\ge 2$ occurs as $P_k(m)/P_k(n)$, where $P_k(z)=\prod_{i=1}^k(z+i)$, $n,m$ are nonnegative integers, $k\ge2$, and $m\ge n+k$. The last condition makes the two blocks disjoint. Every nonsquare occurs infinitely often at length two. For squares there is a finite exact test at length two, and length four adds no ratios at all. Whether every square occurs at some length remains open. [Erdős Problems #686](https://www.erdosproblems.com/686) · [Upstream statement, 1979 reference and formalized cases](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB686%C2%BB/)

See [the quotient 4 search](Search.md) for the main computational result.

## Every nonsquare has infinitely many witnesses

Fix a nonsquare integer $N\ge2$. At length two put $X=2m+3$ and $Y=2n+3$. Since $4P_2(m)=X^2-1$, the equation becomes
$$
 X^2-NY^2=1-N.
$$
We need odd $X,Y$, with $Y\ge3$ and $X-Y\ge4$.

By the classical Pell theorem, $u^2-Nv^2=1$ has positive integer solutions $u,v$. Set $U+V\sqrt N=(u+v\sqrt N)^2$. Then $U=1+2Nv^2$ is odd, $V=2uv$ is even, and $U+V\sqrt N>1$ has norm one. For every $j\ge0$, define
$$
 X_j+Y_j\sqrt N=(1+\sqrt N)(U+V\sqrt N)^j .
$$
Each multiplication preserves the norm and the oddness of both coefficients. The conjugate $(1-\sqrt N)(U+V\sqrt N)^{-j}$ tends to zero, while $X_j+Y_j\sqrt N$ tends to infinity. Hence $Y_j\to\infty$ and $X_j/Y_j\to\sqrt N>1$. All sufficiently large $j$ give distinct admissible pairs $m=(X_j-3)/2, n=(Y_j-3)/2$. The upstream Lean file separately contains a proof of the nonsquare existence statement. [FormalConjectures #686](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean)

## Length four adds no ratios

For any nonnegative integer $z$, let $T(z)=(z^2+5z+2)/2$. This is integral since $z(z+5)$ is even. The two identities
$$
 2(T(z)+1)=(z+1)(z+4),\qquad 2(T(z)+2)=(z+2)(z+3)
$$
give $P_4(z)=4P_2(T(z))$. Thus every length-four ratio is exactly $P_2(T(m))/P_2(T(n))$. The transformed blocks stay disjoint because
$$
 T(m)-T(n)=(m-n)(m+n+5)/2\ge 2\quad(m\ge n+4).
$$
This works for rational as well as integral ratios.

## An exact divisor test for squares at length two

Fix $N=a^2$, $a\ge2$. From a witness form the positive integers $h=aY-X, l=aY+X$. Their product is $a^2-1$, and
$$
 X=(l-h)/2,\qquad Y=(l+h)/(2a).
$$
Conversely, enumerate every divisor $h\mid a^2-1$ with $h<l=(a^2-1)/h$. Retain exactly the pairs for which these expressions are odd integers, $Y\ge3$, and $X-Y\ge4$. Each retained divisor gives one witness, and every witness gives one retained divisor. The fixed-square test and more extensive Pell-sequence descriptions have already been discussed publicly. [Literature and claim index](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0686)

**Prime-power roots.** If $a=p^e$ is a prime power, with $e\ge1$, its square $p^{2e}$ has no representation of length two or four. Indeed,
$$
 0<h=\frac{a^2-1}{aY+X}<\frac{a}{Y+\sqrt{Y^2-1}}<a/5,
$$
where $X^2=a^2(Y^2-1)+1$ and $Y\ge3$. This already excludes $a\le5$. Reducing $hl=a^2-1$ and $h+l=2aY$ modulo $a$ gives $h^2\equiv1\pmod a$.

For odd $p$, $h$ is even. The odd prime $p$ cannot divide both $h-1$ and $h+1$, whose difference is two. Thus $a$ divides one of them. Both are positive and smaller than $a$.

For $p=2$ we have $a\ge8$ and $h$ is odd. If $h>1$, the two positive even integers $h-1,h+1$ differ by two. One has exactly one factor of two, so the other must be divisible by $a/2$. But $h+1<a/5+1<a/2$. If $h=1$, the reconstruction gives $Y=a/2$, an even number. This proves the exclusion by exhausting both cases. The length-four identity transfers the exclusion directly.

## Explicit square witnesses and the remaining question

* For $a=4t+2\ge6$, the divisor $h=1$ gives $Y=a/2$, $X=a^2/2-1$. Both are odd and the separation conditions hold. For example $36=(8\cdot9)/(1\cdot2)$.
* For any odd $Y\ge3$, let $a=4Y^2-1$ and $X=4Y^3-3Y$. Expanding gives $X^2-1=a^2(Y^2-1)$. Again $X,Y$ are odd and $X-Y\ge4$. At $Y=3$ this gives $1225=(49\cdot50)/(1\cdot2)$.
* At length three, $9=(26\cdot27\cdot28)/(12\cdot13\cdot14)$. Thus a prime-power square excluded at lengths two and four can occur at another length. [Upstream witness](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean)

The open question requires either a construction for the remaining squares with unrestricted length or a single square excluded for every length. The upstream entries for $N=4$ and $N=25$ remain open. The [Lean lemmas](Partial.lean) check nonsquare existence, the length-four reduction and the length-two and length-four exclusions for 4. The next argument goes further.

## Quotient 4 is impossible at length six

[Lean proof](Six.lean). Put $x=2m+7$, $y=2n+7$, so $y\ge7$ and $x\ge y+12$. Write
$$F(z)=(z^2-1)(z^2-9)(z^2-25),\qquad Q(z)=2z^3-35z.$$
A solution gives $F(x)=4F(y)$. If $2x\ge3y$, each of the three factors grows by at least $9/4$, impossible. Hence $2x<3y$ and $y\ge25$.

Expanding gives
$$(2Q(y)-Q(x))(2Q(y)+Q(x))=756y^2-189x^2+2700.$$
The right side is positive and strictly less than $3(2Q(y)+Q(x))$. For the upper inequality subtract the right side from the bound and substitute $y=25+t$, $x=y+12+u$. The resulting polynomial has nonnegative coefficients and positive constant. Hence $0<2Q(y)-Q(x)<3$. But every $Q(z)$ is a multiple of 3 since $z^3\equiv z\pmod3$. This contradiction eliminates all starts at length six.
