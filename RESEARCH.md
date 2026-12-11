# Mathematical conjectures in Lean 4

This directory tracks ten specific targets. Three have full proof files adapted from earlier contributors. The other seven have explicit Lean propositions, with proved cases or reductions listed below. Each complete proof is attached directly to its theorem, and the verification script checks its axiom dependencies.

The all-orders work on Erdős Problem 23 includes a literature review, a spectral reduction for Cayley graphs over binary vector spaces, and an exact three-root recolouring calculation. [Erdős 23 research notes](TierA/Erdos23Research.md)

The all-orders density reduction, four-root witness and exact paired-cut experiments have a standalone replay. [Erdős 23 Lean bridge](TierA/LeafBridge/README.md)

A balanced four-label cut construction admits an exact finite optimizer. Two adjacent divided vertices suffice and can be necessary. A separate cut certificate establishes the conjectured bound for graphs mapping to the second Mycielskian of the pentagon, using the published density tails. [Proofs and executable examples](TierA/Erdos23Search/PrismRounding.md)

The original deletion bound holds when removing four vertices makes the graph bipartite. [Odd-cycle transversals and three-colorable graphs](TierA/Erdos23Search/TripartiteProfiles.md)

Five vertices with two neighbors at every outside vertex suffice for the sharp bound, using the published density tails. The finite six-vertex separator case already encodes every three-colorable triangle-free graph. [Restrictions on a counterexample and exact certificates](TierA/Erdos23Search/SeparatorFiveTemplates.md)

| # | Target | Result in this repository |
|---|---|---|
| 1 | Erdős 723, projective planes of order at most 11 | Proved for every possible order except 10, including the exclusion of order 6 by Bruck–Ryser. At order 10 we reproduced the published weight-15 SAT certificate, including the run without added symmetry-breaking clauses. Lean derives the weight-19 identity from explicit hypotheses on the incidence code and its dual. The geometric reduction and remaining search cases still need Lean proofs. [Code theorem](TierA/SmallPlanes/Codes/CodeMoments.lean) [Weight-15 reproduction](TierA/SmallPlanes/Weight15.md) [Partial proof](TierA/SmallPlanes/SmallPlanes.lean) |
| 2 | Erdős 23, triangle-free graphs on 25 vertices | Written deduction from the high-density theorem and McKay’s census. Lean proves the bound for all graphs with at most 77 edges or at least 117 edges and for several structural classes, including three-colourable graphs with at most 84 edges. Exact rational certificates further restrict the computational gap to 91–99 edges. The full Lean proof remains open. [Maximal-graph reduction](TierA/Erdos23Continuation.lean) · [Seven-vertex certificates](TierA/FlagCertificate.md) · [Eight-vertex certificates](TierA/FlagCertificates/UpperBounds/README.md) · [Counterexample searches](TierA/Erdos23Search/README.md) · [Written proof](TierA/README.md) |
| 3 | Erdős 743, almost linear maximum degree | The Lean reductions specialize a large-family packing theorem and derive the tree dichotomy used to apply the leaf and bare-path packing theorems. The integrated proof includes final leaf matching, outdegree repair and a random orientation. The undirected almost-perfect core packing and bare-path packing theorems remain inputs. [Reduction and proposition](TierA/Targets.lean) · [Allen et al.](https://arxiv.org/abs/2106.11720) |
| 4 | Green 65, prime minus one | Full Lean proof. Every sufficiently large subset of the specified size contains two elements whose difference is one less than a prime. Formal proof credited to Matt Harvey. [Proof and provenance](TierA/Green65/README.md) |
| 5 | Izhboldin's theorem | The initial essential nine-form and the field tower have proof files. The tower gives the target conditional on preserving the nine-form. A public Clifford-index proof discharges one of the three geometric inputs. Two geometric inputs remain: anisotropy over the quadric and an obstruction to eight vectors in its pure Pfister form. [Field construction and hypotheses](TierA/IzhboldinTower.lean) [Reduction and proposition](TierA/Targets.lean) · [Izhboldin's paper](https://annals.math.princeton.edu/articles/11033) |
| 6 | OEIS A307804, labelled digraph recurrences | Full Lean proof of Kurkov's independent-column and production-matrix formulas, including the graph specialization in the formal target. Formal proof credited to weizj99. OEIS records prior mathematical proofs of both formulas. [Proof and provenance](A307804/README.md) · [OEIS](https://oeis.org/A307804) |
| 7 | OEIS A177356, rumor termination | An exact infinite family of first hitting times, the published rationality criterion for termination, and a reduction from Erdős 261(ii) to universal termination. [Periodic case](SequenceLemmas/RumorPeriodic.md) Universal termination remains unresolved here. [First-hit theorem](SequenceLemmas/A177356.lean) · [Reduction](RumorReduction.md) · [Full target](https://lefttosolve.com/p/oeis-a177356) |
| 8 | OEIS A215594, continued fractions of a theta quotient | Full Lean proof covering eventual quasi-polynomiality for each fixed digit at even and odd reciprocal inputs, plus the four even-input digit formulas. Formal proof credited to Robert Leshner. [Proof and provenance](A215594/README.md) · [OEIS](https://oeis.org/A215594) |
| 9 | OEIS A262922, gcd recurrence | Proved the exact four-term formula for the named sequence. For every positive seed and every natural parameter, every four updates include a strict drop, and eventual affine behavior of period one is impossible. A new written argument excludes every period for which all residue-class slopes are positive when the parameter is at least 4. Its final finite obstruction has a Lean proof file. The reset case also has a finite exclusion when every reset slope denominator divides 60. The published reduction also bounds the period of any affine tail with a constant residue class. The general reset case remains open. [Reset argument](A262922/reset_cycles.md) [Argument and certificate](A262922/README.md) [Proofs and conjecture](SequenceLemmas/A262922.lean) · [Full target](https://lefttosolve.com/p/oeis-a262922) |
| 10 | OEIS A269304, greatest-prime-factor iteration | Proved infinite families of distinct starts with a common tail. The named example from 314 and 97 meets at 421 after 9 and 33 steps. An attributed reduction leaves two classes of adjacent starts with specific divisor conditions. Coalescence for arbitrary prescribed positive starts remains unresolved here. [Proofs and conjecture](A269304/README.md) · [Full target](https://lefttosolve.com/p/oeis-a269304) |

### Two recurrence results

For **A177356**, choose any base $b\ge2$, positive seed $s$, and positive index $k$. At offset $n=sb^k-k$, the trajectory first reaches zero at exactly step $k$. For $j<k$, its value is $sb^j$. To see the mechanism, take $b=2$, $s=1$ and $k=4$. The offset is 12, so the trajectory is $1,2,4,8,0$ and the fourth modulus is 16.

For **A262922**, the four consecutive terms starting at the one-based index $4t+1$ are exactly $1,4t+5,2(4t+5),4t+5$ for every $t\ge0$. This settles the original recurrence with parameter 2 and seed 1. The catalogue's open conjecture changes the parameter to $R\ge4$ and quantifies over every positive starting value and every positive period.

### Reproduce the checks

With Python 3 and Elan installed, run the following commands from this directory. The Mathlib modules share one pinned dependency cache. The standard-library proofs use Lean 4.19.0.

```sh
elan toolchain install leanprover/lean4:v4.19.0
python3 verify.py core
(cd A307804 && lake exe cache get)
python3 verify.py mathlib
python3 verify.py flags
(cd TierA/SmallPlanes/Codes && lake exe cache get && lake build WeightEnumerator TauCeti.InformationTheory.Coding.Krawtchouk)
python3 verify.py code-moments
python3 A215594/A215594_certificate.py
python3 A262922/positive_slope_certificate.py
```

The verifier checks Lean's exit status and each listed declaration's transitive axiom report. It allows only `propext`, `Classical.choice`, and `Quot.sound`. Each adapted proof includes authorship, the source revision and license information. [GitHub Actions workflow](../.github/workflows/mathematical-conjectures.yml)
