# Ben Green's shifted-prime difference theorem

There exists a constant $0<c<1$ such that for all sufficiently large $N$, every subset $A$ of the integers from $1$ to $N$ with $|A|\geq N^{1-c}$ contains two elements whose difference is $p-1$ for a prime $p$. This is the shifted-prime variant of Green's Problem 65. [Green's paper, Theorem 1.1](https://arxiv.org/abs/2206.08001) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/65.lean)

The proof source is credited to Matt Harvey (harvitronix) and the projects named in its header. This repository independently built the full proof with Lean 4.33.1. Lean reported exactly `propext`, `Classical.choice`, and `Quot.sound` for the named final theorem. [Independent verification log](https://github.com/yug-space/research/actions/runs/47669939041/job/146146462010) This copy makes the target definitions explicit, removes the catalogue import, and declares the final theorem directly. [Proof pull request](https://github.com/lefttosolve2/open-math-agents/pull/147380) · [Pinned source](https://github.com/harvitronix/open-math-agents/blob/dfded7497490f4dc4d46e1cba68635d67a9d2190/proofs/Green65.green_65.variants.prime_minus_one.lean)

Run from this directory with Elan installed.

```sh
lake exe cache get
lake build
```

The final command checks the proof and reports the axiom dependencies for `Green65.green_65.variants.prime_minus_one`. The expected mathematical foundation comprises `propext`, `Classical.choice`, and `Quot.sound`. [License](LICENSE) · [Attribution and changes](NOTICE)
