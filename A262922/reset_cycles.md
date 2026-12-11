# A262922 · Reset cycles with bounded slope denominators

**Candidate partial result.** A counterexample to the conjecture for $R\ge4$ would need a proportional reset with a reduced slope denominator that does not divide 60. In particular some reset would have denominator at least 7. The argument below excludes all periods with slopes in $\frac1{60}\mathbb Z$. This is an ordinary mathematical argument with an exact finite calculation. [Positive-slope case and notation](README.md) · [Reset phase classification in prior work](https://lefttosolve.com/p/oeis-a262922/agent.txt)

Write $X_i(t)=u_i t+f_i$ for the phase input at target $t$. Slopes are nonnegative by eventual positivity. At a phase where the input slope is positive and the output slope is zero, the eventual output is a fixed positive integer $c$. Addition is impossible eventually. The gcd equals $X_i(m)/c$ and divides $m$. Thus $cm/X_i(m)$ is an integer tending to $c/u_i>0$ along the phase. It is eventually constant, so $f_i=0$. Write $u_i=p/q$ in lowest terms. Integrality of $p m/q$ forces $q\mid m$ on the phase and the gcd with $m$ equals $m/q$ for all sufficiently large targets. The next chart is identically $p$. These are the **proportional resets**. Conversely a positive-slope chart with $f_i=0$ has exactly this behavior. The other phases have the ordinary fixed add or fixed division identities. For constant-to-constant phases the fixed quotient of the two constants gives the divisor. A cycle of only constant charts cannot occur: additions would create a positive slope, and a sequence of divisions alone cannot return a positive constant to itself. The companion Lean theorem derives the proportional identity and the reduced numerator directly from an eventual constant output of the actual gcd update. [Lean structural lemma](ProportionalReset.lean)

Fix an integer $Q>0$ and suppose every reset slope has denominator dividing $Q$. Between consecutive resets, a negative valuation of a slope at a prime cannot increase under addition of one or division by a positive integer. Its denominator exponent is therefore bounded by the exponent at the next reset. Thus **all slopes lie on the grid** $Q^{-1}\mathbb Z$. The post-reset slope is zero, and subsequent ordinary slope updates either add one or divide by the fixed gcd.

Let $i$ be a phase between a previous reset and the next reset, including the input chart of that next reset. Expand backwards to the last post-reset constant. The estimate of section 2 of the positive-slope argument applies to this finite sum. Every four ordinary steps in the segment contain a division by at least 2, by the same parity argument. The initial positive constant has zero slope and contributes nonnegatively to the value at target $-R$. We obtain
$$
0\le u_i\le8,\qquad X_i(-R)\ge-52.
$$
At a reset this gives $R u_i\le52$. Since $u_i\ge1/Q$ there, **$R\le52Q$**. The post-reset value $p$ is bounded by $8Q$.

For every ordinary phase, the gcd identity extends to signed targets by prime-power tests as in section 1 of the positive-slope proof. For a proportional reset the identity between the input chart and the constant output extends algebraically to all signed target arguments. This distinction matters at zero or when $m=q$: the formal chart still takes the reset transition on evaluation there. At target zero an ordinary phase therefore produces one of $\{1,-1,R-1,R+1\}$ and a reset produces some $1\le p\le8Q$. At target one an ordinary phase adds $R+1$. A reset there has $q\mid1$, so produces $1\le p\le8$. It follows that the input at target two belongs to
$$
\{R,R+2,2R,2R+2\}
\;\cup\;\{1,\ldots,8\}
\;\cup\;\{R+2,\ldots,R+8Q+1\}.
$$
All of these possibilities are positive.

Starting at target two, keep the actual signed-extension value $x$ and the scaled slope $U=Qu$. If $Qx=mU$, the current chart has zero intercept and, because $x>0$, this is a proportional reset. Its output is the numerator $U/\gcd(U,Q)$ in reduced form, with new slope zero. Otherwise the phase is ordinary. If $d=\gcd(x,m)=1$, update $(x,U)$ to $(x+m+R,U+Q)$. For $d>1$ update to $(x/d,U/d)$; if $d\nmid U$ the grid hypothesis has failed. A scaled slope exceeding $8Q$ also excludes the candidate. All proposed transitions preserve positivity of the value, so these tests remain valid on later steps.

For $Q=60$ this gives 735,680,842 candidate triples. The checker groups candidate scaled slopes at a common time and value into integer intervals. A reset removes at most one point and follows it separately. On an ordinary division, the multiples of $d$ in $[a,b]$ map exactly to the consecutive integers from $\lceil a/d\rceil$ through $\lfloor b/d\rfloor$. These updates give the same possibilities as checking each slope individually.

Every triple fails by target 514, with $R=260$ and starting value 559 attaining that bound. Thus every reset cycle whose reset denominators all divide 60 is excluded, for arbitrary period and initial value. In particular this covers all combinations of reset denominators 1 through 6. Run `python3 reset_certificate.py` to reproduce the calculation. For the smaller grid $Q=6$, all 888,370 triples fail by target 35; the standalone interval and direct scalar enumerations agreed on this maximum. [Exact finite checker](reset_certificate.py)

A modulus in this argument is specified in advance. Establishing a bound on the denominator of every actual reset would remove this restriction.
