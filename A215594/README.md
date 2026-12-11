# A215594 and the continued fractions of a theta quotient

Peter Bala asks whether each fixed regular continued-fraction digit of the theta quotient at reciprocal integers eventually agrees with a quasi-polynomial. Robert Leshner submitted a complete Lean proof covering this assertion and the four even-input digit formulas. This directory packages his proof and gives a separate derivation with an exact integer certificate for the explicit formulas. [OEIS A215594](https://oeis.org/A215594) · [Target statement](https://github.com/lefttosolve2/open-math-agents/blob/f95c0df801df2ecab4544185fab3d22389badd22/statements/oeis-a215594.lean)

## Lean proof and provenance

The declaration `OMA.S_oeis_a215594.main` in [A215594.lean](A215594.lean) directly proves the full upstream proposition. The file combines the statement with Robert Leshner’s Lean proof, submitted with OpenAI Codex assistance. The original proof file has SHA-256 `e076c72337fa8a7c864bed48a743ea292065e6cb3a9f428abedb361624678308`. The proof uses earlier work on A098151 and A247112, credited in the Lean source. [Original proof PR](https://github.com/lefttosolve2/open-math-agents/pull/114225) · [Original statement, proof history and exposition](https://github.com/lefttosolve2/open-math-agents/pull/86904) · [License](LICENSE) · [Notice](NOTICE)

The local project pins Lean 4.33.1 and Mathlib. To reproduce the build and inspect the theorem’s axiom dependencies, run the following commands in this directory.

```sh
lake exe cache get
lake build
lake env lean A215594.lean
```

## Every fixed digit

Let $L_k=(5k^2-3k)/2$ and $H_k=(5k^2+3k)/2$. For $|x|<1$ put

$$
D(x)=1+\sum_{k\ge1}(x^{L_k}+x^{H_k}),\quad
N(x)=1+\sum_{k\ge1}(-1)^k(x^{L_k}+x^{H_k}),\quad A=N/D.
$$

These series converge absolutely. Their quotient has a convergent Taylor expansion with rational coefficients near zero because $D(0)=1$.

**Nonrationality.** If $A=P/Q$ for polynomials over $\mathbb Q$ with $Q\ne0$, then $QN=PD$. In the ordered support $L_1,H_1,L_2,H_2,\ldots$, consecutive gaps are $3k$ and $2k+1$. Once both neighboring gaps exceed $d=\max(\deg P,\deg Q)$, the coefficient block of degrees $L_k$ through $L_k+d$ in $QN-PD$ is exactly the coefficient list of $(-1)^k Q-P$. Infinitely many even and odd $k$ consequently give $P=Q$ and $P=-Q$, a contradiction.

**Floor lemma.** Suppose $Y(m)$ is represented for large real $m$ by a convergent Laurent series in $1/m$ over $\mathbb Q$, with a finite principal part, and $Y$ is not a rational function of $m$. Write $Y(m)=P(m)+h(1/m)$, where $P\in\mathbb Q[m]$ includes the constant term and $h$ vanishes at zero. The analytic germ $h$ is nonzero, hence for large positive $m$ it has a fixed strict sign determined by its first nonzero coefficient. Let $D_0>0$ clear all denominators of $P$. The fractional part of $P(m)$ on integers depends only on $m\bmod D_0$. For $|h|<1/D_0$, if this fractional part is $r>0$, the floor of $Y$ is $P-r$. If $r=0$, the floor is either $P$ or $P-1$, according to the sign of $h$. The same argument gives $0<Y-\lfloor Y\rfloor<1$ throughout each class for all sufficiently large integers.

Fix $b=0$ or $1$. The germ $Y_0(m)=A(1/(2m+b))$ is nonrational because the change of variable has rational inverse $m=(1/x-b)/2$. Start with the single residue class modulo one. Inductively suppose that for each class the current complete quotient agrees eventually with a nonrational Laurent germ over $\mathbb Q$. On that class apply the floor lemma and refine the modulus by the least common multiple with its denominator $D_0$. The digit then agrees with a polynomial $B(m)$ on each new class. The next complete quotient is represented there by the germ $1/(Y-B)$, again convergent Laurent with rational coefficients. It remains nonrational because $Y=B+1/(1/(Y-B))$. The strict inequalities of the lemma ensure that the continued fraction continues at this step. At each fixed depth there are only finitely many classes, so taking a common period and the largest threshold proves the target's eventual quasi-polynomial assertion for both input parities. This argument requires no assertion of irrationality for each individual numerical specialization.

Qian Hu's 2026 dissertation studies this type of stability for rational-coefficient asymptotic expansions in substantially greater generality. [University of New Hampshire dissertation record](https://scholars.unh.edu/dissertation/2988/)

## The four exact digit formulas

Index the integer part by zero. For every $m\ge2$, the digits through index 12 of $A(1/(2m))$ are

$$
0,1,m-1,2,2m^2-1,1,1,m-1,4m+2,m-1,2,2(m^2+m),
2(8m^3-8m^2+6m-3).
$$

For odd $m\ge5$, append $((m-1)/2,1,1,1)$. For even $m\ge6$, append $(m/2,7,1,m/2-2)$. This gives the claimed indices 4, 11, 12 and 16 with the specified thresholds.

To prove these prefixes, let $p/q$ be the last convergent of the proposed prefix and let $p'/q'$ be the preceding convergent. All digits beyond index zero are positive integers. Since the last index is even, every real in the open interval

$$
\left(\frac pq,\frac{p+p'}{q+q'}\right)
$$

has that prefix. Indeed, appending any real complete quotient $s>1$ gives $(sp+p')/(sq+q')$, and the determinant identity for consecutive convergents shows that this map runs through the interval. Successive floor and reciprocal operations recover the proposed digits.

Put $v=2m$. Truncate the two theta sums after $H_4=46$, multiplying by $v^{55}$ to obtain integers $N_4,D_4$. The first omitted exponent is $L_5=55$. All exponents are distinct, so either scaled tail has absolute value at most $\sum_{j\ge0}v^{-j}=v/(v-1)<2$. Further, $D(1/v)>0$. For each endpoint $u/w$, define $\sigma=1$ at the lower endpoint and $\sigma=-1$ at the upper endpoint. Both inequalities follow if

$$
B(t)=\sigma(wN_4-uD_4)-2(w+u)>0.
$$

Use $m=2+t$ for the prefix ending at 12, $m=5+2t$ for the odd prefix and $m=6+2t$ for the even prefix, always with integer $t\ge0$. These substitutions turn every digit into an integer polynomial in $t$. The sum of the digit degrees is at most 13, so the continuant recursion makes every endpoint numerator and denominator a polynomial of degree at most 13. Thus $\deg B\le68$.

The companion certificate computes $c_j=\Delta^jB(0)$ by exact integer differences for $0\le j\le69$. Each of the six margins has $c_0>0$ and all $c_j\ge0$. Newton's finite difference identity $B(t)=\sum_j c_j\binom tj$ proves strict positivity for **every** integer $t\ge0$. The following independently reproducible values identify the six calculations. [Certificate source](A215594_certificate.py)

| Prefix | Endpoint | Degree | Constant Newton coefficient |
|---|---|---:|---:|
| Through index 12 | Lower | 43 | 338398556018593672171707432 |
| Through index 12 | Upper | 44 | 48482424876872545868899366 |
| Odd through index 16 | Lower | 43 | 4398544589558689545415145599542505917882618 |
| Odd through index 16 | Upper | 43 | 6602366429342129363576763399358849714084254 |
| Even through index 16 | Lower | 42 | 4576826407159432853013219680145828821170595194 |
| Even through index 16 | Upper | 40 | 13574318854838854380452092347693746062397714 |

Run `python3 A215594_certificate.py` to reproduce the table and all six coefficient-sign checks. The degree bound and Newton identity justify extrapolation to all parameters in each branch.
