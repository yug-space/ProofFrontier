# ProofFrontier

A Lean 4 research repository for longstanding open conjectures. Each problem has a statement, a source, an attempt and an explicit account of what remains.

**Current status · 12 December 2026** — [22 additional open problems](Classics/README.md) and [Erdős #23](Classics/notes/23.md). **No full resolution of these 23 problems is claimed.** The new selection has dated references from 1941 to 1995. The archive also includes earlier formal proofs and credited adaptations.

## Main results

- [**Erdős #686**](Classics/Ratio.md) asks whether every integer at least two is the quotient of products of two disjoint blocks of consecutive integers of the same length. One missing quotient would disprove it. For quotient 4, Lean excludes lengths 2, 4 and 6 at every starting value. [The computational search](Classics/Search.md) extends the exclusion to every even length through 128 and to every length when $0\le n<10^6$.
- [**Erdős #203**](Classics/notes/203.md) asks for one integer coprime to six that makes every $2^k3^\ell m+1$ composite. [Lean checks](Classics/Diagonals.lean) that $m=3{,}551{,}284{,}569{,}409$ works for every $k=\ell$ and $k=\ell+1$. The [finite rectangle theorem](Classics/Partial.lean) allows the witness to depend on the rectangle.
- [**Erdős #23**](Classics/notes/23.md) asks whether deleting at most $n^2/25$ edges makes every triangle-free graph bipartite. The new note gives a necessary condition on weighted local maxima. [Earlier proofs, searches and remaining cases](TierA/Erdos23Research.md) document the larger effort.
- [**Erdős #773**](Classics/notes/773.md) asks how many squares can have all unordered pair sums distinct. [Lean checks](Classics/Squares.lean) this property for all squares with roots in $[M,M+L]$ when $L^2\le 8M$ and $M\ge1$. The note gives a family of collisions showing this local constant is sharp.

## Proof archive

| Collection | Scope |
|---|---|
| [Earlier ten research targets](RESEARCH.md) | Three complete formal proofs adapted with attribution, seven partial projects. Includes the earlier work on #23. |
| [LeftToSolveTen](LeftToSolveTen/README.md) | Ten exact catalogue statements with a [kernel replay](LeftToSolveTen/receipt.json) and a separate cube construction |
| [Frontier](Frontier/README.md) | Eighteen further formal statements with a [kernel replay](Frontier/receipt.json) |

The archive counts formal statements. A formal statement can cover a restricted version of a question. These counts carry no claim of priority, publication, or acceptance by Left to Solve.

## Reproduce

Use Python 3.10 or later and [Elan](https://github.com/leanprover/elan). Run from the repository root. The pinned Lake project selects Lean 4.33.1 for the checks below.

```sh
(cd TierA/LeafBridge && lake exe cache get)
python3 -B Classics/verify.py
python3 -B Classics/verify.py --live --skip-lean
python3 -B Classics/verify.py --search --skip-lean
python3 -B Classics/check_notes.py
python3 -B Classics/check_tail.py
python3 -B LeftToSolveTen/verify.py
python3 -B Frontier/verify.py
python3 -B verify.py core
```

The core archive uses Lean 4.19.0. See [the archive guide](RESEARCH.md) for its separate Mathlib, graph and coding-theory checks. The classic verifier tests seven partial declarations and replays the compiled module. Python computations and written arguments have separate scopes.

## Research tools and credits

The [Lean 4 skill](.agents/skills/lean4/SKILL.md), [problem selection](.agents/skills/problem-selection/SKILL.md), [adversarial analysis](.agents/skills/adversarial-math/SKILL.md) and [proof audit](.agents/skills/proof-audit/SKILL.md) describe the workflow. See [NOTICE](NOTICE) and the local source manifests for upstream credits. The archive preserves original contributions by weizj99, Robert Leshner, Matt Harvey and other credited authors.
