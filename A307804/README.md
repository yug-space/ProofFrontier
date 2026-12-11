# A307804 · Counting directed graphs by components

The Lean theorem `OMA.S_oeis_a307804.main` proves both recurrences proposed by Mikhail Kurkov for a table of rational component weights with first weight 1. It then specializes both formulas to the exponential generating function for labelled directed multigraphs having indegree and outdegree 2. Loops and parallel arcs are allowed. The graph column in the formal statement is defined by the generating function with connected adjacency matrices as its weights. [OEIS A307804](https://oeis.org/A307804)

## Proof

Write $F(x)=\sum_{n\ge1} b_n x^n/n!$ with $b_1=1$ and $G_k=F^k/k!$. The recurrence that deletes the component of a marked vertex gives $T(n,k)=n![x^n]G_k$. Indeed, $G_{k+1}'=F'G_k$ yields that recurrence by binomial convolution, and the initial columns and constant terms agree. Since $F=x+O(x^2)$, the diagonal entries are 1.

For the independent column recurrence, put $I(x)=\sum_{j\ge2}c_{j-1}x^j/j!$, with $c$ given by the auxiliary recursion in the statement. Multiplying the series shows that the recursion is equivalent to $IF'=xF'-F$. Multiplying this identity by $G_{k-1}$ yields $IG_k'=xG_k'-kG_k$ for $k\ge1$. Taking the exponential coefficient of degree $n$ gives

$$
(n-k)T(n,k)=\sum_{j=2}^{n-k+1}\binom nj c_{j-1}T(n-j+1,k).
$$

The upper limit follows because $G_k'$ has order $k-1$. [Marco Mantovanelli's derivation](https://mathoverflow.net/a/510377)

For the production matrix, let $H$ be the compositional inverse of $F$ and define $D=F'\circ H=\sum_{i\ge0}d_i x^i/i!$. Then $D(F)=F'$. Substitution in $G_{k+1}'=F'G_k$ gives $G_{k+1}'=\sum_{j\ge k}\binom jk d_{j-k}G_j$. At degree $n$, all terms with $j>n$ vanish. This gives the row recurrence in the Lean statement for every $n,k$, including the empty sum when $k>n$. The only regular one-vertex adjacency matrix is $[2]$, so the graph specialization satisfies the required normalization. [Tom Copeland's production matrix argument](https://mathoverflow.net/a/490571)

## Verify

From this directory with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean A307804.lean
```

The last command prints the axiom dependencies of the main theorem. The project pins Lean 4.33.1 and the full Mathlib dependency graph.

## Provenance

The existing Lean proof is credited to GitHub user **weizj99**. The upstream batch verifier accepted it and reported dependencies within `propext`, `Classical.choice` and `Quot.sound`. This directory combines the upstream statement and proof into one module, retaining the original theorem type and placing the proof directly on its declaration. [Original statement](https://github.com/lefttosolve2/open-math-agents/blob/1a28df3c5e4a62510793c849fb329dc90912942c/statements/oeis-a307804.lean) · [Original Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/1a28df3c5e4a62510793c849fb329dc90912942c/proofs/oeis-a307804.lean) · [Upstream verifier verdict](https://github.com/lefttosolve2/open-math-agents/pull/173093#issuecomment-7347891051)

The upstream Lean sources are distributed under the Apache License 2.0. [License](LICENSE) · [Notice](NOTICE)
