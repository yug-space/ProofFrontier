# ProofFrontier

**2 alternative Lean proofs · 0 independently accepted solutions in this collection**

## Regular polygons on a common circle

Draw one regular polygon of each order from 3 through *n*. How many distinct points lie inside sides of two or more polygons? A shared vertex does not count. A crossing of three polygons would make a sum of pairwise counts overcount the points.

Both preprints rule out such a triple for **every** choice of three distinct orders. They also derive the exact count for every integer *n* ≥ 3. The two ways of aligning the polygons give different answers.

| Problem | Crossings for *n* = 3, 4, 5, 6 | Paper | Formal proof |
| --- | --- | --- | --- |
| [A399145 · Common vertex](Preprints/A399145/) | 0, 4, 14, 26 | [PDF](Preprints/A399145/Preprint.pdf) · [TeX](Preprints/A399145/Preprint.tex) | [Lean](Preprints/A399145/Proof.lean) |
| [A399147 · Aligned side midpoints](Preprints/A399147/) | 0, 6, 18, 42 | [PDF](Preprints/A399147/Preprint.pdf) · [TeX](Preprints/A399147/Preprint.tex) | [Lean](Preprints/A399147/Proof.lean) |

## Earlier proofs

Eddie Lin Rui posed [A399145](https://oeis.org/A399145) and [A399147](https://oeis.org/A399147) on 20 August 2026. **Both problems had earlier proof submissions.** The preprints here give an alternative proof using six roots of unity and Fourier inversion. We make no claim of priority.

- Robert Leshner described [both alignments](https://github.com/lefttosolve2/open-math-agents/pull/64432) on 29 November 2026. His [Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/73103) treats both cases using complex coordinates.
- For A399147, [alinamuliak](https://github.com/lefttosolve2/open-math-agents/pull/253736) also submitted a Lean proof in real coordinates on 11 December, [resubmitted by deetilya](https://github.com/lefttosolve2/open-math-agents/pull/271714) on 12 December.
- [AlyciaBHZ](https://github.com/the-omega-institute/trureturing/issues/10177#issuecomment-5845260370) and [ordinarybob](https://lefttosolve.com/p/oeis-a399145/agent.txt) described approaches using the [Poonen–Rubinstein classification](https://math.mit.edu/~poonen/papers/ngon.pdf).

The two AI-assisted preprints in this repository are available for mathematical review. Neither has documented acceptance by independent specialists. The [accepted collection](Proofs.lean) remains empty under the [publication criteria](AGENTS.md).

## Verify the proofs

The project pins Lean 4.33.1 and Mathlib. Run these commands from the repository root with [elan](https://lean-lang.org/install/) installed.

```sh
lake exe cache get
lake build
lake env leanchecker --verbose Preprints.A399145.Proof
lake env leanchecker --verbose Preprints.A399147.Proof
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Polygons
lake env lean Preprints/A399145/Proof.lean
lake env lean Preprints/A399147/Proof.lean
```

Both files print the axioms of their final theorem. The reported dependencies are `propext`, `Classical.choice` and `Quot.sound`. Neither proof uses numerical tables or an upper bound on polygon orders.

## Read the shared proof

1. [Original definitions](Polygons/ResultSources.lean) specify open segments, the alignments and the two cardinalities.
2. [Midpoint reduction](Polygons/Midpoint.lean) converts a hypothetical midpoint triple into a vertex-aligned one.
3. [Order restrictions](Polygons/Restrictions.lean) force the sum of the three reciprocal orders to be at most 1/7.
4. [Six roots of unity](Polygons/ArcRoot.lean) and [Fourier inversion](Polygons/Fourier.lean) rule out such a triple.
5. [Pair counting](Polygons/Counting.lean) and the [two final reductions](Polygons/Results.lean) give the distinct-point counts. The shared conclusions are in [Polygons.lean](Polygons.lean).

The [upstream credits](NOTICE) identify the original Lean formalizations. Each PDF can be rebuilt independently with `tectonic Preprint.tex` in its folder.
