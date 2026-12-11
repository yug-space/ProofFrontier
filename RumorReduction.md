# Rumor termination implies Erdős Problem 261(ii)

The full A177356 conjecture asserts that every running-modulus sequence eventually reaches zero, for every integer base $b>1$, offset $n>0$, and initial natural number. Erdős 261(ii) asks whether every $n>0$ has a representation of $n/2^n$ as a sum of at least two terms $a/2^a$ with distinct positive indices $a$. The implication below only needs termination for the particular choices $b=2$ and $z_0=n$. [A177356 statement](https://lefttosolve.com/p/oeis-a177356) · [Erdős 261(ii)](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/261.lean)

The quotient-digit expansion is the finite telescoping calculation behind Lemma 1 of Dearden and Metzger. Here the starting value is chosen to match the numerator in Erdős’s question. [Dearden and Metzger, *Running Modulus Recursions*](https://cs.uwaterloo.ca/journals/JIS/VOL13/Dearden/dearden3.pdf)

Fix $n\ge2$. For each $j\ge1$, divide $2z_{j-1}$ by $n+j$, with quotient $q_j$ and remainder $z_j$. We have $z_0=n<n+1$ and $0\le z_{j-1}<n+j$ for every $j\ge2$ by the preceding division. Hence $q_j\in\{0,1\}$. Rearranging the division equation gives

$$
\frac{z_{j-1}}{2^{n+j-1}}-\frac{z_j}{2^{n+j}}
=q_j\frac{n+j}{2^{n+j}}.
$$

Let $m$ be any index with $z_m=0$. Summing from $j=1$ to $m$ gives

$$
\frac{n}{2^n}=\sum_{\substack{1\le j\le m\\q_j=1}}\frac{n+j}{2^{n+j}}.
$$

All selected indices are distinct and greater than $n$. The first quotient is 1, since $n+1\le2n<2(n+1)$. If it were the only selected quotient, the identity would give $2n=n+1$, contrary to $n\ge2$. Thus the sum has at least two terms. For $n=1$, use the representation just obtained for $n=2$, since $1/2=2/2^2$.

In particular, proving termination for all $n$ with the OEIS entry's fixed initial value $z_0=1$ would require a separate argument to obtain the varying initial values used here. The implication applies to the universal termination statement specified by the problem catalogue.
