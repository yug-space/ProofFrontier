# Erdős Problem 23 at arbitrary order

Let $N=|V(G)|$, let $d=2|E(G)|/N^2$, and write $D(G)$ for the minimum number of edges to delete to make $G$ bipartite. The conjecture asks whether $D(G)\le N^2/25$ for every triangle-free graph. The version on $5n$ vertices is equivalent by uniform blow-ups. A cut of $G$ gives $D(G[t])\le t^2D(G)$, and sampling one vertex independently from each twin class in an optimal cut of $G[t]$ gives the reverse inequality. A balanced five-cycle blow-up attains $1/25$. Left to Solve lists the full conjecture as open and the 25-vertex variant as a literature result awaiting a complete Lean proof. [Full problem](https://lefttosolve.com/p/Erdos23.erdos_23) · [25-vertex variant](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5) · [Erdős’s 1992 exposition](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/587)

The Lean bridge reduces the full statement to the published large-order density theorem and a middle case for maximal graphs. Lean checks the finite-order transfer, including both density endpoints. A six-vertex table passes every tested three-root switch and a four-root switch rejects it. [Theorems, witnesses and replay](LeafBridge/README.md)

## What the adversarial search established

A counterexample on $N$ vertices must have more than $N/49$ vertex-disjoint pentagons in every maximal packing. This follows unconditionally from an ordered weighted loss bound below $51/1000$ for the pentagon-free remainder and an explicit cost for reinserting each pentagon. [Packing restriction and proof](Erdos23Search/PentagonPacking.md)

Any strict weighted violation admits a fractional packing of pentagons occupying more than $5/49$ of the actual vertex weight. Every nonnegative vertex pricing of total at least one on each pentagon must have weighted cost greater than $1/49$. Separately, the sharp conjecture holds unconditionally for every graph mapping to a triangle-free template tiled by pentagons whose interactions form a forest. A 35-edge graph on three pentagons shows why a proof on general templates must allow more flexible local cuts. [Weighted cover and forest proofs](Erdos23Search/PentagonPacking.md) · [Three-pentagon obstruction](Erdos23Search/TriplePentagonObstruction.md)

A 375-vertex triangle-free, three-colorable graph disproves sufficiency of the optimized independent-pair average in the open density interval. Its best average bound is 5,626, one above the Erdős allowance. An explicit cut deletes 4,144 edges, and exhaustive enumeration verifies this is optimal. The witness also explains how a test could pass all 445,738 eligible uniformly weighted catalogue entries of orders 17 and 18 and still fail at larger orders. [Graph and exact replay](Erdos23Search/PairSurplusSearch.md) · [Lean certificate](LeafBridge/PairSurplusBarrier.lean)

The combined strategy of using either the pair average or the best merge of global color classes also fails. On a 985-vertex graph their bounds are 38,835 and 45,242 against 38,809 allowed deletions. An individual cut deletes 28,520 edges. Lean characterizes individual cuts with a free residual coloring as precisely those with a bipartite shore and a three-colorable complement. [Characterization and exact counterexample](Erdos23Search/IndividualPairSearch.md)

Lean proves the sharp bound at every order for triangle-free graphs with no two vertex-disjoint odd cycles without any external density theorem. Its extension to arbitrary graphs mapping to such a template uses the published density tails. The new 40-cut certificate gives a quarter bound for arbitrary weights whenever removing a pentagon leaves a bipartite graph. A separate repaired-neighborhood cut passed every in-band catalogue entry of orders 17 and 18. [Proof, limits and reproducibility](Erdos23Search/PentagonPacking.md)

Lean also proves the sharp bound for a triangle-free graph split into five equal-mass classes arranged around a cycle. If each class has mass $L$, write $I$ for a vertex's neighbor mass inside its own class and $C$ for its neighbor mass in the two nonconsecutive classes. The condition $5I+6C≤L$ at every positive-weight vertex suffices. A harmonic mixture of the five cuts extends the theorem to unequal class masses. [Proof and examples](Erdos23Search/PairSurplusCuts.md)

## All vertex weights on templates of order at most 17

Combining the published density tails with the complete maximal triangle-free catalogue and exact cut certificates gives the conjectured bound for every finite graph mapping into a triangle-free template on at most 17 vertices. Arbitrary positive class sizes and missing edges are allowed. The census verifies 25,380 uniform cut mixtures. One further template requires a choice between five mixtures according to its vertex weights. Its best fixed-mixture loss fraction, $35/139$, exceeds the uniform threshold $800/3197$. The conditional five-mixture inequality was checked in Lean. Catalogue completeness and the exhaustive uniform certificates are external to Lean. [Catalogue and certificates](Erdos23Search/WeightedCoreCensus.md) · [Exceptional template proof](LeafBridge/ExceptionalSeventeen.lean)

The real-weight conjecture is now equivalent in Lean to the precise finite problem. If an $r$-vertex weighting of total one exceeds the threshold by $\gamma$ in ordered loss, any integer $M>2r/\gamma$ gives an unweighted counterexample on at most $5M$ vertices by assigning $5\lfloor M w_i\rfloor$ copies to vertex $i$. Nonuniform class sizes and zero weights are included. Combining that equivalence with the published theorem puts the selected positive weighted core itself strictly inside the middle density band. [Equivalence](LeafBridge/WeightedTransfer.lean) · [Explicit rounding](LeafBridge/RoundWitness.lean) · [Weighted obstruction theorem](LeafBridge/WeightedObstruction.lean)

A balanced four-label cut construction admits an exact finite optimizer. Two adjacent divided vertices suffice and can be necessary. A separate cut certificate establishes the conjectured bound for graphs mapping to the second Mycielskian of the pentagon, using the published density tails. [Proofs and executable examples](Erdos23Search/PrismRounding.md)

A five-vertex set with two neighbors at every outside vertex suffices for the conjectured bound at every order, using the published density tails. We also verified a stronger cut bound for pentagon-free triangle-free graphs and an exact search for unequal prism partitions. [Five-vertex proof and certificate census](Erdos23Search/SeparatorFiveTemplates.md) · [Pentagon transversal bounds](Erdos23Search/PentagonTransversal.md) · [Unequal-partition theorem](LeafBridge/PrismFreeMass.lean)

Graphs that become bipartite after deleting at most four vertices satisfy the sharp bound. An order-dependent theorem needs no external input when an odd-cycle transversal has at most two fifteenths of the vertices. A separate reduction captures every weighted three-colorable graph in one explicit template family. [Proofs and exact cut certificates](Erdos23Search/TripartiteProfiles.md) · [Three-color search](Erdos23Search/ThreeColorCuts.md)

## Literature and the remaining band

| Source | What the result supplies |
| --- | --- |
| Erdős (1975 conference, proceedings published in 1976) | The original problem asks for the sharp deletion bound. The 2021 paper identifies the Aberdeen proceedings as the source. [Bibliographic reference 2](https://arxiv.org/html/2103.14179v1#bib.bib2) |
| Erdős, Faudree, Pach and Spencer (1988) | Neighborhood and edge-neighborhood cuts give density-dependent bounds. Their stability argument improves the universal asymptotic coefficient $1/18$ by a positive constant. [Paper](https://www.renyi.hu/~p_erdos/1988-12.pdf) |
| Erdős, Győri and Simonovits (1992) | Uniform blow-up transfer and extremal analysis near Mantel density. The transfer preserves the normalized deletion number, allowing any finite counterexample to be made arbitrarily large. [Paper](https://korandi.org/docs/misc/erdos_gyori_simonovits.pdf) · [Transfer used in BCL, §2.3](https://arxiv.org/html/2103.14179v1#S2.SS3) |
| Krivelevich (1995), Keevash and Sudakov (2006), Norin and Yepremyan (2015), Bedenknecht et al. (2019) | Sparse-half results apply to regular graphs. A balanced cut in a regular graph has equal internal edge counts on its two sides, so a half with at most $N^2/50$ edges gives the desired cut. The results have degree, density or homomorphism hypotheses. [Krivelevich](https://erdosproblems.ai/wiki/library/extremal_graph_theory/krivelevich_1995_edge_distribution_triangle_free_graphs/claim_p3) · [Keevash and Sudakov](https://erdosproblems.ai/wiki/library/extremal_graph_theory/keevash_2006_sparse_halves_triangle_free_graphs/theorem_1_1) · [Norin and Yepremyan](https://arxiv.org/abs/1311.5818) · [Bedenknecht et al.](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf) |
| Balogh, Clemen and Lidický (2021) | The extended abstract gives a global $N^2/23.5$ bound and the sharp bound in the density tails. Scaling and padding give the graphon-normalized cutoffs $d\le0.2486$ and $d\ge0.3197$. The middle band **$0.2486<d<0.3197$** remains. [Paper](https://arxiv.org/abs/2103.14179) · [Finite-order transfer](https://erdosproblems.ai/wiki/research/leads/triangle_free_density_tails) |
| Balogh, Clemen, Lidický, Norin and Volec (2023) | The least signless Laplacian eigenvalue satisfies $q_{\min}\le15N/94$ by comparing strong homomorphism counts of paths on four and three vertices. Turning a general real eigenvector into a binary cut is an additional problem. [Paper and Lemma 2.3](https://arxiv.org/html/2204.00093#S2) |
| Brandt and Thomassé, with the Vega calculation of Davis (2026) | The classification above minimum degree $N/3$ gives special homomorphism families. In the unresolved band the average degree itself is below $N/3$. Davis reports a weighted proof for the Vega family with rational checks. [Classification used by Łuczak, Polcyn and Reiher](https://onlinelibrary.wiley.com/doi/full/10.1002/jgt.22682) · [Vega result and scope](https://itsdavis.com/solved-conjectures/results/erdos-23-vega/) |
| Ferudun (2026) | The claim through $N=200$ was withdrawn after errors were found in the flag certificates. Integrality still shows how a sufficiently small error in a valid graphon bound can give an exact bounded-order result. [Withdrawal record](https://arxiv.org/abs/2606.28041) · [Author’s correction](https://github.com/AlperTheKing/ErdosProblems/blob/0588f49ac1a51bfafb2b5f8d7e71bffb265f936d/problems/23/README.md) |
| Xiang (December 2026) | Clebsch separates several cut prescriptions from the true optimum. The order-nine single-root local-cut computation reports $0.043645$, above both $1/25$ and the BCL global bound. I replayed the barrier checker and the order-seven LDLᵀ checker. The latter verified the global $10/219$ bound and sharp coefficients on its intervals $[0.1,0.195]$ and $[0.37,0.395]$. [Preprint](https://hexagonmath.org/2612.00911v1) · [Checkpoint](https://github.com/xccElephant/erdos23-barriers-order9/tree/6e12898eeea97079f3f3e623fe452ca569458d61) |
| Coloured maximum-cut and weighted-extremal work (2026) | Carrying the old cut in the sampled state avoids a local-cut envelope. Least-support reweighting, hereditary recutting, and joint marginals for two active cuts give stronger constraints. A finite two-root trap falsifies the implication from vertex and deterministic two-root stability. The full-band exact certificate remains open. [Coloured approach](https://erdosproblems.ai/wiki/research/triangle_free_bipartization/proof_sketch) · [Two-root trap](https://erdosproblems.ai/wiki/research/triangle_free_bipartization/two_root_switching_traps) |

## A spectral exclusion for all binary Cayley graphs

The full conjecture is equivalent to allowing arbitrary vertex weights on triangle-free binary Cayley graphs. A 1,120-vertex example shows that every single parity cut can exceed the allowance in the middle density interval. A cut using two parity tests meets it. [Exact reduction and obstruction](Erdos23Search/CubelikeHull.md)

Let $A$ be a finite elementary abelian 2-group and $G=\operatorname{Cay}(A,S)$, with $0\notin S$. For $N=|A|$, its signless Laplacian acts by

$$
(L^+f)(x)=\sum_{s\in S}\bigl(f(x)+f(x+s)\bigr).
$$

The complex characters of $A$ form a basis and take values in $\{1,-1\}$. A character $\chi$ has eigenvalue $2k_\chi$, where $k_\chi=|\{s\in S:\chi(s)=1\}|$. The character cut leaves precisely $Nk_\chi/2$ edges monochromatic, since each preserved generator contributes a matching of $N/2$ edges. Choosing a character for a least eigenvalue gives a cut with loss $Nq_{\min}/4$, which attains the Rayleigh lower bound for cuts.

The published spectral estimate yields $D(G)\le 15N^2/376<N^2/25$ for every triangle-free graph in this family. Lean checks the character basis argument, the edge count, and the bipartite subgraph construction from the stated spectral premise. The published spectral estimate is an external input to this Lean result. [Lean reduction](Erdos23Cubelike.lean) · [Spectral theorem](https://arxiv.org/abs/2204.00093)

I independently reconstructed all six square rows in Lemma 2.3 and enumerated all 388 labelled triangle-free graphs on five vertices. There were 377 strictly positive margins and 11 zero margins, with least positive margin $25031/166355145$. Each zero-margin graph has at most one edge. The verifier uses exact rational arithmetic. [Independent replay](Erdos23Search/Spectrum/check_path_certificate.py) · [Authors’ ancillary verifier](https://arxiv.org/src/2204.00093v4/anc/lemma23.sage)

## A three-root obstruction to extending the Clebsch trap

Use the published two-root trap’s Clebsch template and colouring mask 831, with equal template class sizes. Retain supported edges within an old cut side with probability $q$ and crossing edges with probability $p$. The old cut has limiting loss $12q/256$ and the limiting edge density is $2(12q+28p)/256$. For old loss at least $1/25$ and density above $0.2486$, we have $q\ge64/75$ and $p>7/10$.

Number the coloured profiles by $\chi(v)+2b_1+4b_2+8b_3$, where the $b_i$ record adjacency to the roots. The following switches have strictly negative expected changes in monochromatic mass. Distinct roots can belong to the same template class.

| Crossing retention $p$ | Root parts | Profile mask to flip | Upper bound for gain scaled by $16^2$ |
| --- | --- | --- | --- |
| $[7/10,19/20]$ | $(2,2,4)$ | 424 | $-533867987/8100000000$ |
| $[19/20,1]$ | $(2,5,6)$ | 5950 | $-514369/375000$ |

The endpoint profile probabilities determine a polynomial for each gain. Its Bernstein basis functions are nonnegative and sum to one, so the largest coefficient is a valid upper bound on the parameter box. At every admissible pair of rates the limiting cut has an improving three-root switch. For fixed parameters the expected improvement is of order $N^2$, while edges incident to the roots contribute $O(N)$. The bounded-differences argument used for the original construction gives an improving switch with probability tending to one in the finite randomly thinned blow-ups. A separate heuristic search varied all 40 retentions for this template and colouring. All 114 evaluations, including repeated candidates, had an improving switch in the limiting profile calculation. [Exact graph and polynomial replay](Erdos23Search/ColoredFlags/check_three_root_retention.py) · [Lean polynomial bounds](Erdos23ThreeRootRetention.lean) · [Original trap](https://erdosproblems.ai/wiki/research/triangle_free_bipartization/two_root_switching_traps)

## Exhaustive search of cyclic Cayley graphs

The programme enumerates symmetric sum-free generator sets in $\mathbb Z/N\mathbb Z$ with degree density strictly between the two BCL cutoffs. When it adds a generator pair $\{\pm a\}$, the constraints forbid generators produced by adding or subtracting two chosen representatives, and forbid the preimages of a chosen generator under doubling. This handles triangles whose three generators are distinct as well as those that repeat a generator pair.

For each set, the search tries the cuts $x\mapsto [kx\bmod N<\lceil N/2\rceil]$ for $1\le k<N$. The cut loss is calculated in integers from the edges of each generator pair. The check counts generator sets in the labeled cyclic groups, allowing isomorphic graphs to occur more than once. A direct subset enumeration independently matched the generator counts for orders 13 through 25. [Search code](Erdos23Search/circulant_band.cpp)

The exhaustive runs covered **60,181,809** generator sets at orders **3–100** in the middle-density band. Every set had a witnessed cut meeting the conjectured bound.

## What remains

The full conjecture remains open in the middle-density band. A proof along the coloured route still needs an exact certificate that uses stronger consequences of global optimality or a structural reduction covering the remaining graphs. The verified 25-vertex Lean case now covers all graphs through 77 edges and the separate three-colour improvement through 84 edges. The available exact arithmetic certificates for 25 vertices leave 91–99 edges as the range where the 25-deletion bound has yet to be obtained on that computational route. [25-vertex Lean reduction](Erdos23Continuation.lean) · [Exact eight-vertex certificates](FlagCertificates/UpperBounds/README.md)

Reproduce the checks from the maths directory.

    python3 TierA/Erdos23Search/Spectrum/check_path_certificate.py
    python3 TierA/Erdos23Search/ColoredFlags/check_three_root_retention.py
    c++ -O3 -std=c++20 TierA/Erdos23Search/circulant_band.cpp -o /tmp/erdos23-circulant-band
    /tmp/erdos23-circulant-band 3 100

A recursive three-cut argument now proves the conjecture on maximal triangle-free graphs in the middle-density interval with arbitrarily large required template order. It includes all Andrásfai homomorphic preimages and a family outside them. The argument permits new three-label assignments in each induced part. Its exact error inequality still applies to graphs of higher chromatic number. [Construction, proof scope and replay](Erdos23Search/PrismFamily.md)
