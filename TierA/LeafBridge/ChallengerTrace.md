# Triangle-free graphs with a sign eigenvector near the least eigenvalue

**Theorem.** Let $G$ be a triangle-free simple graph of positive order $n$. Suppose its adjacency matrix has an eigenvector with every entry equal to +1 or −1 and eigenvalue $-μn$. Write $-Ln$ for the smallest adjacency eigenvalue. If $L-μ≤1/400$, the cut given by the sign vector leaves strictly fewer than $n²/25$ edges monochromatic. The class includes irregular graphs and cuts with unequal side sizes. The empty graph satisfies the conclusion directly.

Normalize the adjacency matrix by $n$. Split it as $A=C+B$, where $C$ contains within-side edges and $B$ crossing edges. Both are symmetric and entrywise nonnegative. Conjugation by the diagonal sign matrix takes $C+B$ to $C-B$, so $LI+C±B$ are positive semidefinite. Triangle-freeness gives $\operatorname{tr}(CB²)=0$ and $\operatorname{tr}(A³)=0$.

## A trace inequality for a compression

On any orthogonal compression let $C_1,B_1$ denote the two compressed matrices. Set $T=LI+C_1$. We have $-T≤B_1≤T$, hence $B_1=T^{1/2}KT^{1/2}$ for a symmetric contraction $K$. This follows by inverting $T^{1/2}$ on its support. Vectors in the kernel of $T$ lie in the kernel of both positive matrices $T±B_1$.

In a $C_1$ eigenbasis write $c_i$ for the eigenvalues. Fix $x=-(c_i+c_j)/2$. The entrywise inequality is

$$
(147x-45L)(L+c_i)(L+c_j)≤32L(c_i²+c_j²)/2.
$$

If $147x≤45L$ the left side is nonpositive. In the other case, $0≤x≤L$. The two products satisfy $(L+c_i)(L+c_j)≤(L-x)²$ and $x²≤(c_i²+c_j²)/2$. Substitution of $y=L-x$ in $(x+y)(32x²+45y²)-147xy²=(4x-3y)²(2x+5y)$ proves the inequality.

Multiply each entry bound by $K_{ij}²$ and sum. The row and column squared norms of $K$ are at most one. Symmetry gives the mixed trace bound

$$
-147\operatorname{tr}(C_1 B_1²) ≤ L[32\operatorname{tr}(C_1²)+45\operatorname{tr}(B_1²)].
$$

## Removing regularity and the balance condition

Let $d$ be the number of monochromatic edges divided by $n²$, and $X$ the number of crossing edges divided by $n²$. Each vertex has crossing degree minus within-side degree equal to $μn$, so $X=d+μ/2$. Suppose $d≥1/25$. Write $δ=L-μ$. The global normalized mean degree is $k=4d+μ$. If $ρ$ is the largest eigenvalue of $A$, then $ρ≥k$, $\operatorname{tr}(A²)=k$, and the vanishing cubic trace yields $ρ³≤L(k-ρ²)$. Consequently $k²≤L(1-k)$, using $k>0$.

This forces $μ≥1/18$. Indeed $k≥4/25+μ$, $μ≥-1/400$ and $0≤δ≤1/400$. With $s=4/25$, the function $g(u)=(s+u)²-(u+1/400)(1-s-u)$ decreases for $-1/400≤u≤1/18$ and $g(1/18)=299/324000>0$, contrary to $k²≤L(1-k)$. In particular the two sign classes are nonempty.

Let $p,q$ be their population fractions, with $p+q=1$. Let $P$ project onto the two normalized class indicators and $Q=I-P$. In the $P,Q$ blocks write

$$
 C=\begin{pmatrix}C_0&U^T\\ U&C_1\end{pmatrix},\qquad
 B=\begin{pmatrix}B_0&V^T\\ V&B_1\end{pmatrix}.
$$

Here $C_0=\operatorname{diag}(α_p,α_q)$, $α_p=X/p-μ$, $α_q=X/q-μ$; $B_0=βJ$, where $β=X/\sqrt{pq}$ and $J$ swaps the two coordinates. Write $U=[u,v]$, supported on the first and second classes respectively, and $h=\sqrt{p/q}$. The sign eigenvector equation implies $V=[v/h,hu]$. The correction terms in squared traces are $2\lVert U\rVert_F²$ and $2\lVert V\rVert_F²$.

Expanding the cubic trace gives
$$
-\operatorname{tr}(C_1 B_1²)=(α_p+α_q)β²+E,
$$
where
$$
E=\operatorname{tr}(C_0V^TV)+\operatorname{tr}(V^T C_1 V)
 +2\operatorname{tr}(U^TVB_0)+2\operatorname{tr}(U^TB_1V).
$$

Put $T_u=u^T(LI+C_1)u$ and $T_v=v^T(LI+C_1)v$. Compression of $LI+C_1+B_1$ to the span of $u,v$ gives $|u^T B_1 v|≤\sqrt{T_u T_v}$, since $C_1$ preserves the two classes and $B_1$ exchanges them. Therefore
$$
2(h+h^{-1})u^T B_1 v ≥ -(h²+1)T_u-(1+h^{-2})T_v .
$$

Collect the coefficient of $\lVert u\rVert²$ in $E+(2L/147)(32\lVert U\rVert_F²+45\lVert V\rVert_F²)$, bounding $u^T C_1u$ above by the spectral radius of the within-first-class graph times $\lVert u\rVert²$. The resulting coefficient is at least $A(r)-p/2$, where $r=p/q$ and
$$
A(r)=(1+r)(2+r)d+(r²/2+11r/98+64/147)μ-(57r+83)δ/147 .
$$
Indeed, before subtracting the within-class spectral radius, the coefficient is $rα_q+2hβ-(1+r)L+(64+90r)L/147$. Substitution gives the displayed $A(r)$. For $v$ the same calculation exchanges $p,q$. The spectral radius of a triangle-free graph on $pn$ vertices is at most $pn/2$. Each row sum of its adjacency matrix squared is at most the number of edges, as the neighbors of a vertex form an independent set. Mantel's bound then yields the assertion.

Use $d≥1/25$, $μ≥1/18$ and $δ≤1/400$. The lower bound on $529200(1+r)[A(r)-p/2]$ is
$$
35868r³+102159r²-143920r+54389>0.
$$
The quadratic has positive leading coefficient and $4(102159)(54389)-143920²=1512337004>0$. Thus the entire variance correction is nonnegative, for all population splits.

## Finishing the cut bound

Put $α=2d$, $γ=2X$. Since $pq≤1/4$, we have $β≥γ$, $α_p+α_q≥2α$, and $α_p²+α_q²≥2α²$. Inserting these estimates and the nonnegative variance correction in the mixed trace bound gives
$$
147(2αγ²)≤L[32(2d-2α²)+45(2X-2γ²)].
$$

Set $a=4d$ and $b=4X$. Then $a≥4/25$, $b≥a$, $2L=b-a+2δ$, and the inequality becomes $147ab²≤(b-a+2δ)H$ for $H=32a(1-a)+45b(1-b)≤77/4$.

In the polynomial $F(a,b)=147ab²-(b-a)H$, the difference $F(a,b)-F(s,b)$ factors as $a-s$ times
$$
102b²+13b+32(a+s)b+32(a+s)-32(a²+as+s²).
$$
It is nonnegative for $s≤a≤b$, since each of $a²,as,s²$ is at most $b²$. Finally,
$$
F(s,b)=(45b+108/25)(b-11/30)²+43b/2500+1677/15625>1/10 .
$$
The trace inequality would instead give $F(a,b)≤2δH≤77/800<1/10$. This contradiction proves the theorem.

The scalar and finite-array trace argument, gap margin, and variance arithmetic are checked in Lean. The graph-to-matrix compression and spectral derivation above are mathematical proofs in prose. A general cut need not be a sign eigenvector. A certificate using a nonconstant diagonal in place of $LI$ also loses commutation with $C_1$, which the entrywise proof uses. [Lean lemmas](ChallengerTrace.lean)

## A cut with nonconstant local imbalances

**Stability theorem.** Let $v$ be any sign vector, normalized to unit Euclidean norm. The associated cut satisfies the strict bound if its Rayleigh quotient for the normalized adjacency matrix $A$ is within $10^{-10}$ of the least eigenvalue. This statement imposes no eigenvector equation on $v$.

Set $μ=-v^TAv$, $δ=L-μ$, and again suppose $d≥1/25$. By double-counting, $X=d+μ/2$ still holds. The proof from the whole-graph cubic trace above gives $μ≥1/18$ and $p,q≥1/16$, since $X≤pq≤\min(p,q)$. Every eigenvalue of $A$ lies between $-L$ and $ρ$, with $L,ρ≤1/2$ by the triangle-free spectral radius bound. In the spectral distribution determined by $v$, the pointwise inequality $(λ+L)(ρ-λ)≥0$ gives
$$
\lVert(A+μI)v\rVert²≤δ(ρ+μ)≤δ.
$$

Let $μ_i$ denote the crossing degree minus the internal degree at vertex $i$, divided by $n$. The last squared norm equals the mean of $(μ_i-μ)²$. In a class of size $pn$, let $e$ be its normalized indicator and $z_i=(μ_i-μ)/\sqrt{pn}$ on that class. The symmetric correction $D_p=ze^T+ez^T-(e^Tz)ee^T$ is supported there, maps $e$ to $z$, and has squared Frobenius norm at most $2\lVert z\rVert²$. Take the direct sum $D$ of the two corrections. It has rank at most four and
$$
\lVert D\rVert_F ≤ \sqrt{32δ} ≤ η,\qquad η=6\cdot10^{-5}.
$$
Then $A'=A+D$ has $v$ as an exact eigenvector with eigenvalue $-μ$. Use $C'=C+D$ as the within-class matrix, retain $B$, and replace the spectral floor magnitude by $L'=L+η$. The two semidefinite inequalities still hold, also after compression. The principal block and variance formulas apply verbatim to $C',B$. The difference $L'-μ≤1/400$. The spectral radius upper bound for a compressed within-side block is now $p/2+η$. The previous variance bound in fact gives $A(r)>p/2+1/1000$. To check this, subtract $530(1+r)$ from the earlier lower-bound cubic. Its quadratic part still has positive minimum because $4(102159)(53859)-144450²=1142923824>0$.

The perturbation contributes two trace errors. First, $|\operatorname{tr}(C'B²)|=|\operatorname{tr}(DB²)|≤η\operatorname{tr}(B²)≤η$. Second, $\operatorname{tr}(C'²)≤2d+3η$, by Frobenius Cauchy–Schwarz and $\lVert C\rVert_F≤1$. Since $L'≤1$, the right-hand side of the unscaled principal-block trace bound increases by at most $(147+3\cdot32)η=243η$. The final normalized inequality becomes
$$
147ab²≤(b-a+2(δ+η))H+972η .
$$
This would give $F(a,b)≤2(δ+η)(77/4)+972η<0.061$, contrary to $F(a,b)>1/10$.

The five-cycle shows the limitation on using this sufficient condition for all graphs. Its best cut deletes one of its five edges and attains $n²/25$ exactly, so it cannot satisfy either strict-bound theorem. [Formal scalar stability estimates](ChallengerTrace.lean)
