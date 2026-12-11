# A finite cut certificate for Erdős 23 on 25 vertices

For a triangle-free simple graph with 25 vertices and either at most 86 edges or between 105 and 116 edges inclusive, some two-colouring has at most 25 monochromatic edges. Deleting those edges leaves a bipartite graph. The proof below uses exact finite sums. The Python verifier proves positivity of the resulting rational inequalities. Lean proves the graph theorem through 76 edges, including exact sampling without replacement, the fair tie bits, and the construction of a bipartite subgraph. The higher edge counts use the Python-checked rational certificates. Lean also verifies the rooted partial-colouring bound, the seven-vertex sampling identities, and the signs of the square and consecutive-integer rows. Lean classifies every induced seven-set into exactly one of the 107 types and checks the positivity of all 25 numerical certificates. Together the certificates contain 2,146 weighted terms. Identifying the stored coefficients with the graph sampling formulas for every row is the remaining step on these edge ranges. [Atlas theorem](FiniteFlagAtlas.lean) · [Exact dual replay](FlagCertificates/Replay/Verified.lean) [Rooted cuts](FlagPolicySampling.lean) · [Sampling and moment identities](FiniteFlagSampling.lean)

## A random cut for at most 74 edges

Pad a graph of smaller order to 25 with isolated vertices. Choose a uniform 12-subset of vertices and give its elements signs +1 and its complement signs −1. At a vertex of degree d, set w(d)=2 if d is odd and at least five, and w(d)=1 otherwise. Give v the colour determined by the sign of

    w(d) z_v − ∑_{u adjacent to v} z_u.

Break zero ties by independent fair coins, then flip all colours with probability 1/2. Each vertex has a fair marginal colour after the global flip.

Fix an edge of endpoint degrees d and e. Its endpoints have disjoint other-neighbour sets because the graph is triangle-free. Let i,j be the endpoints' membership indicators for the 12-subset. Let h,k be the numbers of other neighbours of the respective endpoints in the subset. The number of choices is

    C(d−1,h) C(e−1,k) C(25−d−e,12−i−j−h−k),

where an out-of-range binomial coefficient is zero. The unnormalised conditional correlation is this count times the product of the two threshold signs, using sign(0)=0. Independent fair tie-breaking makes that convention exact. Adding the sum of these correlations to C(25,12) and dividing by 2 C(25,12) gives the collision probability. Checking the integer pairs 1≤d≤e and d+e≤25 gives the maximum 129097/371450, attained at (1,14). Thus for m≤74 edges the expected number of monochromatic edges is at most 74·129097/371450<26. Some colouring has integral loss at most 25. [Lean graph theorem](BalancedCutGraph.lean) · [Sampling proof](BalancedCutSampling.lean) · [Arithmetic](BalancedCutArithmetic.lean) · [Python calculation](FlagCertificates/check.py)

## A mixture of two cuts for at most 76 edges

When every degree is at most eleven, use the first rounding rule with probability two thirds. With probability one third change the weight to zero at degrees one and two, two at degrees seven through ten, and one otherwise. For every pair of endpoint degrees, Lean counts both collision probabilities on exactly the same 12-subset sample space. The greatest value of their mixture is $50593/148580$, attained at endpoints of degrees five and eleven. Since $76\cdot50593/148580<26$, there is a cut with at most 25 monochromatic edges. The existing neighborhood argument handles any graph with maximum degree at least twelve. [Mixture proof](BalancedCutMixture.lean) · [Combined theorem](Erdos23Reduction.lean)

## Certificates for 75 through 86 edges and 105 through 116 edges

Suppose every colouring of a fixed graph G with m edges misses at least 26 edges. Let p_H denote the probability that a uniformly random 7-subset induces unlabelled triangle-free graph H. The verifier checks completeness of the 107 seven-vertex types by successively adding a vertex with an independent neighbourhood, starting at order zero. The vector p has nonnegative entries summing to one.

Every certificate entry specifies an inequality with coefficient row R on these 107 types. It satisfies R·p≤0 under the supposition. An equality entry can take either sign. Rows have four forms.

* **Rooted edge counts.** Select ordered, distinct roots of a specified isomorphism type, using its lexicographically smallest edge mask. Each root is its own category. Every other vertex belongs to the category given by its adjacency mask to the roots. Assign each category −1, +1 or 0. Vertices in nonzero categories receive the specified colours. Apply the balanced random cut above jointly to the graph induced by the zero categories. Edges with one such endpoint are monochromatic with probability 1/2 by marginal fairness. Edges with two such endpoints are monochromatic with probability at most 129097/371450. By hypothesis the expected loss is at least 26 for each root choice. These bounds give a linear inequality after summing over roots. For a root tuple of size r, a sampled edge using a distinct tuple of t outside vertices receives the factor (25−r)_t/(7−r)_t, where (x)_t is a falling factorial. For example an edge outside the roots has t=2. This inverse sampling probability recovers the full graph count upon summing over the 7-subset distribution, up to the same positive probability that the roots were sampled.
* **Fixed edge count.** Giving every edge weight one recovers exactly m for each root choice. This gives an equality for each rooted type.
* **Squares.** For fixed ordered roots let X_F count the s-subsets of outside vertices inducing rooted flag F, up to permutations of the s unlabelled vertices. For any integer vector v, the quantity −(∑_F v_F X_F)² is nonpositive. The joint counts X_F X_J include overlapping subsets. Each pair with union of size t receives the factor (25−r)_t/(7−r)_t. All certificates have r+2s≤7, so every such term can be sampled.
* **Consecutive integers.** For any integer a, −(X_F−a)(X_F−a−1)≤0. The verifier recovers the linear and constant terms from the same joint counts using ∑_F X_F=C(25−r,s). Its integer row includes the harmless positive common multiplier C(25−r,s)².

Each JSON entry gives the row descriptor and integer multiplier, with a nonnegative multiplier on every inequality. The verifier reconstructs each row from the graph atlas, divides by its maximum absolute coefficient, and adds the weighted rows using exact rational arithmetic. Every coordinate of this sum is strictly positive for each listed edge count. Its dot product with p is therefore positive, contradicting the sum of the inequalities. No maximality assumption is needed.

For 77 edges, a shorter dual uses only eight partial-colouring rows and five fixed-edge rows. Lean verifies the 107 coefficients of each row, transports their formulas to actual induced seven-sets, and proves the 25-edge cut theorem for every triangle-free graph on 25 vertices with 77 edges. [Lean graph theorem](Flag77Graph.lean)

The certificates at 105 through 116 edges use the same four row families. A linear-programming search selected rooted cuts, consecutive-integer inequalities and integer approximations to negative moment-matrix eigenvectors. The checker reconstructs all 107 coefficients from each saved list of integer multipliers. These twelve certificates apply without degree or maximality assumptions.

To reproduce with Python 3.12 and NumPy, NetworkX and Numba installed, run the following from the maths directory. The certifying arithmetic uses Python integers and fractions. The graph counts use 64-bit integers with a combinatorial bound on joint-count array entries. The checker also processes a redundant 74-edge certificate as a cross-check.

```sh
python TierA/FlagCertificates/check.py
```

## The remaining finite problem

The published universal bound β(G)≤n²/23.5 gives β(G)≤26 when n=25. Ferudun withdrew the preprint’s finite-range proof on 6 December 2026 after finding errors in its computational certificates. [Author’s correction](https://github.com/AlperTheKing/ErdosProblems/blob/0588f49ac1a51bfafb2b5f8d7e71bffb265f936d/problems/23/README.md) Its ancillary independent gate checks a numerical residual budget and reads one saved Boolean eligibility verdict. The full certificate suite references additional moment tables and cache files. The standard Lean flag-algebra compiler treats Flagmatic extremal density certificates. A kernel proof through this route also needs the semantic connection between the envelope and bipartization. The finite certificates above use separate combinatorial inequalities. [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179) · [Ferudun's preprint and ancillary files](https://arxiv.org/abs/2606.28041) · [Lean flag-algebra compiler](https://github.com/taeyool/lean-flag-algebras-release)

### Historical replay of Ferudun’s withdrawn certificate

In Proposition 2.2, the graph order is $N=5n$, so $N=25$ uses $n=5$. If Theorem 3.2's graphon bound holds on the middle density band, the proposition gives β(G) ≤ 25 + 625δ/2 there. The archived rational δ satisfies δ < 1/20000, hence 625δ/2 < 1/64. Integrality then gives β(G) ≤ 25. The paper uses the Balogh–Clemen–Lidický theorem for the two density tails. [Ferudun, Proposition 2.2 and Theorem 3.2](https://arxiv.org/html/2606.28041v1#S2)

All 13 entries in the v1 archive's SHA-256 manifest matched on replay. In the extracted `anc` directory the unchanged gate ran with Python 3.12 and NumPy 2.3.5.

```sh
shasum -a 256 -c SHA256SUMS
python3.12 step1_v2_independent_gate.py
```

The gate checked nonnegativity of 394 Gram weights, including the 87 weights in the declared support, and checked the exact identity $a_7+a_8=1$. It recovered the saved value

```text
δ = 21642965260808215764969346692426756225594007 / 445715542131112582219485585645190814873007000000
```

For the 12,172 state inequalities the gate reads the saved `valid` field. The producer's verifier uses three additional files, `cp_cache.pkl`, `c5lift_cache.npz` and `horn_cert_state_it16.pkl`. These are absent from the arXiv v1 archive and the author's linked Git tree at the cited revision. The Git tree contains the two helper modules `prove_cert.py` and `flag_exact.py` omitted from the archive. An independent replay of the state inequalities remains outstanding. [Archived gate](https://arxiv.org/src/2606.28041v1/anc/step1_v2_independent_gate.py) · [Producer's verifier and helper modules](https://github.com/AlperTheKing/ErdosProblems/tree/c888ed4a2fabfc84b561ce0276807ff6afb82c4d/bridge/flagsdp)

As a separate finite check, the archived `brute_dmono.py` enumerates cuts of each unlabelled triangle-free graph produced by nauty. We built nauty 2.8.9's `geng` and placed a symlink to it at `../../tools/nauty2_8_9/geng.exe` relative to `anc`, as required by the archived `flag_engine.py`. Running `python3.12 brute_dmono.py 9 10` gave the following results. This script selects the band using $e/\binom N2$, while Proposition 2.2 uses the step-graphon density $2e/N^2$. [Archived brute-force checker](https://arxiv.org/src/2606.28041v1/anc/brute_dmono.py) · [nauty 2.8.9 source](https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz)

| Vertices | Triangle-free graphs | Largest $2β/N^2$ in the script's band | Edges and maximum cut at that value | Largest $2β/N^2$ over all densities |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 1,897 | 4/81 | 10, 8 | 4/81 |
| 10 | 12,172 | 4/100 | 12, 10 | 8/100 |

The public Lean flag-algebra example suite contains seven certificates. Its triangle-free examples bound densities of edges, three-vertex paths, four-cycles and five-cycles. None of the seven certifies a bound on the number of edges to remove to obtain a bipartite graph. Balogh, Clemen and Lidický state the high-density bound in Theorem 2(b) of the six-page EuroComb paper. Their proof sketch uses inequalities tailored to cuts and a stability argument near density $2/5$. Balogh lists the journal version as being prepared. [Lean example inventory](https://github.com/taeyool/lean-flag-algebras-release/blob/439d3e64e02ff044a5e8b2b01937f8d7f36c84b6/README.md) · [Theorem 2 and proof sketch](https://arxiv.org/pdf/2103.14179#page=3) · [Author’s publication list](https://sites.google.com/view/jozsefbaloghmath/publications)


For the fixed-edge rows with one root, each seven-vertex sample contributes $6000$ times its edge count minus $420m$. Every edge of the host occurs in exactly $\binom{23}{5}=33649$ samples, and there are $\binom{25}{7}=480700$ samples. Thus the nine stored rows sum to zero on the histogram of any graph with the corresponding number of edges. Lean verifies this graph identity, two specific consecutive-integer rows, and an actual three-root cut coefficient on each of the 107 representatives. [Fixed-edge histogram theorem](FlagFixedHistogram.lean) · [Consecutive-integer rows](FlagMomentOne.lean) · [Three-root cut](FlagCutThree.lean)
