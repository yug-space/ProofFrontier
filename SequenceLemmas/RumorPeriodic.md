# Which quotient digits could a nonterminating rumor sequence have?

Fix integers $b\ge2$, $a\ge1$ and $z_0$. Define $z_{j+1}$ and $q_j$ to be the remainder and quotient when $bz_j$ is divided by $a+j+1$. From step 1 onward, $0\le z_j<a+j$ and $0\le q_j<b$. Dearden and Metzger proved that eventual periodicity of the quotient digits forces a zero. Their formulation asks whether the real number with those base-$b$ digits is rational. The argument below derives the periodicity criterion by taking finite differences directly in the recursion. [Dearden and Metzger, Theorem 2](https://cs.uwaterloo.ca/journals/JIS/VOL13/Dearden/dearden3.pdf)

### The published rationality criterion

Theorem 2 of Dearden and Metzger applies to an arbitrary integer seed. With the indexing above, it says that if $\sum_{t\ge0}q_t/b^{t+1}$ is rational, then all sufficiently late remainders are zero. The first quotient can be negative or exceed the digit range. The Lean translation removes that first term before applying the base-expansion theorem to the remaining digits. The authors' Conjecture 3 is that rationality holds for every orbit. [Theorem 2 and Conjecture 3](https://cs.uwaterloo.ca/journals/JIS/VOL13/Dearden/dearden3.pdf#page=3) · [Lean translation](RumorPeriodic.lean)

Dearden, Iiams and Metzger also give a criterion for normalized initial values $0\le z_0<a$. The orbit terminates exactly when the greedy preimage of $z_0/b^a$ under their function $\rho_b$ has a terminating base-$b$ expansion. The distinction between that particular preimage and an arbitrary preimage matters because the function can take the same value more than once. Their Conjecture 13 gives the corresponding universal statement. [Corollary 12 and Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL14/Dearden/dearden3r.pdf#page=12)

### A finite test for three equal blocks

For a stride $p$ set $D_j=z_{j+2p}-2z_{j+p}+z_j$. Whenever $q_j=q_{j+p}=q_{j+2p}$, subtracting the three division identities gives $D_{j+1}=bD_j$. The terms with the shared digit cancel because the moduli form an arithmetic progression. If the length-$k$ blocks starting at $s,s+p,s+2p$ agree, then $D_{s+k}=b^k D_s$. For $s\ge1$ the bounds on remainders give $|D_{s+k}|\le4(a+s+k+2p)$. Hence $b^k>4(a+s+k+2p)$ forces $D_s=0$. The three blocks may be disjoint.

### The descent on the period

Suppose an orbit never vanishes and its digits are eventually periodic. Choose the least possible positive eventual period $p$ and discard its preperiod, updating $a$ accordingly. The finite test with arbitrarily large $k$ gives $D_s=0$ for each $s$. Thus $d_s=z_{s+p}-z_s$ is $p$-periodic and $z_{s+mp}=z_s+md_s$. The bounds on this expression for arbitrarily large $m$ imply $0\le d_s\le p$.

Subtracting the steps at $s$ and $s+p$ gives $d_{s+1}=bd_s-pq_s$. If $d_s=0$, nonnegativity forces $d_{s+1}=q_s=0$ and the same holds thereafter. The positive remainders would multiply by $b$ at each step while $z_{s+p}=z_s$. If $d_s=p$, the bounds $q_s\le b-1$ and $d_{s+1}\le p$ force $q_s=b-1$ and $d_{s+1}=p$, again propagating forward. The remainders then strictly decrease because $z_{s+1}-z_s=(b-1)(z_s-a-s-1)<0$. Both endpoints are impossible.

Every $d_s$ therefore belongs to $\{1,\ldots,p-1\}$. Its successor is uniquely determined by $bd_s\bmod p$, and $q_s=(bd_s-d_{s+1})/p$. Among $d_0,\ldots,d_{p-1}$ two coincide. From these positions the subsequent slopes and digits agree term for term, producing a positive eventual digit period less than $p$. This contradicts minimality.

### Consequence for the generating function

**For a fixed orbit, its ordinary generating function $Z(x)=\sum_{j\ge0}z_jx^j$ is D-finite over $\mathbb Q$ if and only if the orbit reaches zero.** This deduction uses the periodicity criterion above. The holonomic and analytic deductions in this section are given as mathematical proofs.

If the orbit reaches zero then $Z$ is a polynomial. Conversely, suppose $Z$ is D-finite. Its coefficient sequence is P-recursive, meaning that its shifts satisfy a nontrivial linear dependence with polynomial coefficients in the index. Equivalently, all forward shifts of $z$ span a finite-dimensional vector space over $\mathbb Q(j)$, treating sequences that agree eventually as equal. To see the equivalence, solve the polynomial relation for its highest shift outside the finitely many zeros of that coefficient and apply successive shifts. [Richard Stanley, *Differentiably finite power series*, Theorem 1.5](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf)

For each $h\ge0$, the quotient sequence satisfies $q_{j+h}=(bz_{j+h}-z_{j+h+1})/(a+j+h+1)$. All its shifts lie in that same finite-dimensional space. Clearing denominators gives a recurrence $\sum_{i=0}^r P_i(j) q_{j+i}=0$ for all sufficiently large $j$, with $P_i\in\mathbb Q[j]$ and $P_r\ne0$.

Only finitely many length-$(r+1)$ blocks of tail digits exist. For every block $(w_0,\ldots,w_r)$ occurring infinitely often, $\sum_i P_i(X)w_i$ has infinitely many integer roots and is the zero polynomial. Discard a finite prefix containing all occurrences of all blocks that occur only finitely often. Choose an integer $u$ with $P_r(u)\ne0$. The remaining tail satisfies the constant-coefficient recurrence $\sum_i P_i(u)q_{j+i}=0$. If $r=0$, the tail vanishes. Otherwise its next digit is determined by its previous $r$ digits. A repeated $r$-tuple exists and forces an eventually periodic tail. The periodicity criterion proves termination. This finite-alphabet argument is a univariate instance of a known rationality principle. [Jason Bell and Shaoshi Chen, *Power Series with Coefficients from a Finite Set*](https://arxiv.org/abs/1606.04986)

An orbit that avoids zero has $1\le z_j<a+j$ for $j\ge1$, so $Z$ has radius of convergence exactly 1. The preceding result excludes rational $Z$, since every rational power series with rational coefficients is D-finite. Rationality over $\mathbb C$ would also imply rationality over $\mathbb Q$ here: a normalized denominator of any fixed degree solves a system of linear equations with rational coefficients supplied by the tail coefficients of $Z$. A consistent system in finitely many unknowns has a finite row basis and a rational solution. The Pólya–Carlson theorem now implies that the entire unit circle is a natural boundary for $Z$. An unconditional proof of A177356 still needs a reason that every orbit avoids this second possibility. [Pólya–Carlson theorem, statement and references](https://shura.shu.ac.uk/17223/1/Miles-TowardsaPoly-CarlsonDichotomy%28AM%29.pdf)

### Restrictions on a least counterexample

A separate contributed Lean reduction uses induction on the offset. At base two a least normalized counterexample can be restricted to an even offset and an odd seed. For larger bases the remaining offsets share a factor with the base and the seed has no predecessor from a smaller normalized state, with the exact gcd conditions in the statement. This gives restrictions independent of the rationality criterion. [Attributed reduction by Killerbee437](https://github.com/lefttosolve2/open-math-agents/pull/201262)
