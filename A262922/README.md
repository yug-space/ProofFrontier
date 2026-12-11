# A262922 · Excluding affine tails with all slopes positive

**Candidate result for review.** For **every** $R\ge4$ and any positive initial value, the gcd recurrence has no eventually affine residue-class description in which *every* slope is positive. The proof below applies to periods of any size. Its analytic and arithmetic reductions are written in ordinary mathematics. A short exact-integer certificate verifies the final finite calculation. The remaining case of the full conjecture is an affine tail with a zero-slope residue class. [Exact target](https://github.com/lefttosolve2/open-math-agents/blob/f95c0df801df2ecab4544185fab3d22389badd22/statements/oeis-a262922.lean) · [OEIS A262922](https://oeis.org/A262922)

The four-seed reduction, the four-update division bound and the rational slope intervals already appear in the public work on this problem. We give their proofs to make explicit the assumptions behind the certificate. The proposed bound on slope denominators uses translations of the affine formulas and the common recurrence they satisfy on rational inputs. [Prior reductions and attribution](https://lefttosolve.com/p/oeis-a262922/agent.txt)

## 1. The period and its transitions

At target time $m$, let $x(m)$ be the **input**. Thus the output is $x(m+1)$, the gcd is $\gcd(x(m),m)$, and the additive increment is $m+R$. The initial value is $x(2)$. An affine residue-class tail means that for some $T\ge1$, for all sufficiently large $m$ we have $x(m)=X_i(m)$ with $i=m\bmod T$ and $X_i(t)=u_i t+f_i$. This is equivalent to the vanishing second differences in the target since each residue class is then an arithmetic progression. Choose the **least** such $T$. We assume all $u_i>0$. This property is unaffected by passing from a given period to a smaller one because slopes agree on the intersections of the progressions. We have $Tu_i\in\mathbb Z$, and $X_i(m)\in\mathbb Z$ for every signed $m\equiv i\pmod T$.

Each phase has a fixed update for all sufficiently large times. If addition occurs infinitely often on a phase, equality of affine functions gives $X_{i+1}(t+1)=X_i(t)+t+R$ identically. This precludes division at large positive times. Otherwise only divisions occur eventually. Their integer divisors converge to $u_i/u_{i+1}$ because both slopes are positive. They are therefore eventually a single integer $g_i\ge2$. In that case $g_i X_{i+1}(t+1)=X_i(t)$ identically. For an addition set $g_i=1$. Since $g_i$ divides every sufficiently large target on a phase, $g_i\mid T$. Also $f_i\ne0$, since $f_i=0$ would give $X_i(m)=a m/b$ with coprime positive integers $a,b$ and $b\mid m$ on the phase. Then $\gcd(X_i(m),m)=m/b$ would grow without bound.

The equality $\gcd(|X_i(m)|,|m|)=g_i$ extends to **every** signed $m\equiv i\pmod T$. For any prime power $q^k$ choose arbitrarily large $m'=m+Tq^k j$. The inputs differ by $Tu_iq^k j$, so both arguments of the gcd agree modulo $q^k$. This verifies each prime-power divisibility test, including when one argument is zero. Both cannot be zero because $f_i\ne0$.

Every four consecutive updates contain a division. Otherwise choose the first even target $e$ in that block. Coprime inputs at $e$ and $e+2$ must both be odd, but the two intervening additions change the value by $2e+1+2R$, an odd number. The same property holds cyclically for the word of phases because every finite window of that word occurs at arbitrarily large positive times. There is at least one addition in the word because repeated division would strictly decrease every positive slope.

Let $P=\prod_{i=0}^{T-1}g_i$, $B=\operatorname{lcm}_i g_i$, and let $D$ be the least common denominator of the slopes. One complete turn gives $(P-1)u_i\in\mathbb Z$ for every $i$, by iterating the maps $u\mapsto u+1$ and $u\mapsto u/g$. Consequently $D\mid P-1$, $D\mid T$, $B\mid T$, and $\gcd(D,B)=1$. Each $Df_i$ is an integer, by evaluating $DX_i$ at one integer on its phase.

## 2. Uniform estimates at the origin

Translate the target coordinate while retaining the same cyclic update word. At phase $i$ and real target $t$, the expression $X_i(t)$ consists of contributions from earlier additive steps. An addition $j$ steps before the input contributes $(t-j+R)/Q_{i,j}$, where $Q_{i,j}$ is the product of the $g$'s of the intervening $j-1$ steps. Divisions contribute no additive term. Iterating the affine identities backwards by $K$ steps leaves a remainder $X_{i-K}(t-K)$ divided by the product of those $K$ divisors. The numerator grows at most linearly in $K$ because there are finitely many charts, while the denominator is at least $2^{\lfloor K/4\rfloor}$. The remainder tends to zero. The series of contributions converges absolutely, with $Q_{i,j}\ge 2^{\lfloor(j-1)/4\rfloor}$.

It follows that $0<u_i\le8$ and $|f_i|\le C=8R+52$. Indeed, the sum of $2^{-\lfloor(j-1)/4\rfloor}$ over $j\ge1$ is 8. The sum with the additional factor $j$ is $\sum_{k\ge0}(16k+10)/2^k=52$. At $t=-R$, the contributions are strictly negative at additions, so $-52\le X_i(-R)<0$.

## 3. Every slope is an integer

Assume that a prime $p$ divides $D$. It divides $T$ and is coprime to $B$. Write $p^h\Vert T$, $S=T/p^h$, and $a=v_p(D)\le h$. For each $d\in\{0,S,2S,\ldots,(p^h-1)S\}$ define the translated input

$$
Y_d(n)=X_{(n+d)\bmod T}(n),\qquad n\in\mathbb Z.
$$

Only the phase label shifts. In particular the addition in its affine update is still by $n+R$. Moreover $Y_d(n)=X_{n+d}(n+d)-u_{n+d}d$, with phase subscripts understood modulo $T$. Thus its denominator divides $p^a$, since the first term is integral and $S$ contains the whole prime-to-$p$ part of $D$.

All these rational sequences obey the **same deterministic update**. Given $y\in\mathbb Z[1/p]$ and target $n$, compute
$$
b(y,n)=\prod_{q\mid B}q^{\min(v_q(B),v_q(y),v_q(n))},
$$
where the product ranges over primes and $v_q(0)=+\infty$. Add $n+R$ if $b=1$ and divide by $b$ otherwise. Indeed, for $q\mid B$ the slope denominator is a $q$-unit, and $d$ is divisible by $q^{v_q(B)}$. Thus $Y_d(n)$ and $X_{n+d}(n+d)$ agree modulo this prime power, and so do $n$ and $n+d$. The signed extension from section 1 shows that the product is exactly the old divisor $g_{n+d}$. The affine identities now establish the update for all $n$.

At any fixed time the $p^h$ translated inputs are distinct. If two agreed, deterministic evolution would give $X_{n+d_1}(n)=X_{n+d_2}(n)$ for all sufficiently large $n$. Within each residue class modulo $T$ this equality holds at infinitely many distinct arguments. Hence the corresponding affine functions are identical. The entire cyclic list of charts is invariant under the nonzero shift $d_2-d_1$ modulo $T$, so $\gcd(T,|d_2-d_1|)<T$ is an affine period, violating minimality.

We count the possibilities for the translated **output at target zero**, which is $Y_d(1)$. Set $f=X_d(0)\ne0$. For any prime $q\ne p$, target integers $m\equiv d\pmod T$ can be chosen arbitrarily large and divisible by arbitrarily high powers of $q$. This follows from $\gcd(T,q^k)\mid S\mid d$ (including $d=0$) and the Chinese remainder theorem. For such $m$, choose $v_q(m)$ larger than both $v_q(f)$ and $v_q(f)-v_q(u_d)$. Then $v_q(u_dm+f)=v_q(f)$ exactly, which gives $v_q(g_d)=v_q(f)$ from the gcd at this large positive target. In particular all the primes outside $p$ cancel in $f/g_d$. Since $g_d$ is coprime to $p$, we obtain

$$
f/g_d=\pm p^e,\qquad -a\le e\le\lfloor\log_p C\rfloor .
$$

The lower bound uses the denominator of $Y_d(0)$, and the upper bound uses $|f/g_d|\le C$. Only the more precise denominator matters here. Since $p\mid D$, some slope has valuation $-a<0$. Adding 1 preserves negative valuation, and dividing by a $p$-unit preserves it too. Thus **every** slope has valuation $-a$. For each of the $p^h-p^{h-1}$ choices of $d=jS$ with $p\nmid j$, the input $Y_d(1)$ is an integer minus $d$ times a slope of valuation $-a$. It therefore has valuation exactly $-a$. At target zero the output is $\pm p^e$ on division or $R\pm p^e$ on addition. In either case negative valuation $-a$ forces $e=-a$. Thus there are only four possible values of $Y_d(1)$ for those shifts. Distinctness yields
$$p^{h-1}(p-1)\le4.$$

In fact $h\ge a+1$. Otherwise $Tu_0$ is an integer unit modulo $p$. Since $f_0=X_0(0)$ is an integer, we can choose arbitrarily large $k$ with $f_0+kTu_0\equiv0\pmod p$. The input and target $kT$ then both have factor $p$, contradicting $p\nmid B$. Thus $h\ge2$. An odd prime would give $p^{h-1}(p-1)\ge6$, a contradiction.

It remains to show that 2 divides $B$, so cannot divide $D$. Suppose every $g_i$ is odd. Every even target must have odd input, by the signed gcd identity. Division by an odd integer preserves the parity of a signed integer. For even $R$, the even target zero preserves the parity of its odd input, while target one necessarily adds the odd number $1+R$. This makes the input at target two even, a contradiction. For odd $R$, the odd target three preserves parity under either possible operation. The even target two, with odd input, necessarily adds its odd increment $2+R$. The resulting even parity persists through target three, contradicting the odd input required at target four. This rules out 2 and proves $D=1$.

## 4. A small finite obstruction settles the positive-slope case for every parameter

Now $1\le u_i\le8$ are integers. At any division $g_i=u_i/u_{i+1}\le8$, and at an addition $g_i=1$. The unshifted signed extension at target zero gives $|f_0|=g_0\le8$. By section 2 the **same chart**, evaluated at the real argument $-R$, satisfies $f_0-Ru_0\ge-52$. Consequently $R\le Ru_0\le52+f_0\le60$. This evaluation uses an affine identity for a chart, so $-R$ need not be in the target-zero residue class.

On the unshifted trajectory, division at target zero gives output $\pm1$, and addition gives $R\pm1$. At target one the gcd is always 1. Hence the input at target two belongs to $\{R,R+2,2R,2R+2\}$. All four numbers are positive for $R\ge4$, and subsequent signed updates coincide with the original positive recurrence.

For each of those inputs start with $W=0$, $Q=1$. Advance the ordinary recurrence. On an addition set $W\leftarrow W+Q$. On a division multiply $Q$ by the divisor. After each update the current alleged slope is $(W+u_{\rm start})/Q$, by induction on the number of updates. Thus the interval $(W/Q,(W+8)/Q]$ must contain an integer. It fails this test exactly when
$$
\left\lfloor W/Q\right\rfloor=\left\lfloor (W+8)/Q\right\rfloor .
$$

The certificate checks this condition for all $57\cdot4=228$ seeds with $4\le R\le60$. Every seed produces an empty interval by target 22. The last one is $R=9$, input 9. This contradiction excludes every remaining positive-slope case. Run `python3 positive_slope_certificate.py` to reproduce the finite calculation. [Exact-integer checker](positive_slope_certificate.py)

For $4\le R\le60$, `positive_tail_has_fractional_slope` connects the finite check to the original sequence. If an affine tail of period $T$ has all slopes positive, then some increment $a(n+T)-a(n)$ has a nonzero remainder modulo $T$. Indeed, if every increment were divisible by $T$, dividing each by $T$ would give positive integer slopes obeying the same four-seed updates. The finite certificate excludes them. The argument that every positive slope must be integral (§3) and the deduction of $R\le60$ for an arbitrary putative tail (§4) remain outside this Lean theorem. [Lean reduction](ProportionalReset.lean) · [Finite certificate](SlopeCertificate.lean)

### Two remaining cases in an attributed reduction

Takagi-Masao reduces the strictly positive slope case to ruling out a periodic sequence of gcds for four starting values, $R$, $R+2$, $2R$, and $2R+2$. For a putative affine tail with a constant residue class and period $T$, the same submission derives $R+3\le T$ and $2^R\le24576T$. Its final implication retains both the four-seed exclusion and the general constant-class exclusion as explicit assumptions. [Attributed Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/208011) · [Standalone Lean file](ProportionalReset.lean)
