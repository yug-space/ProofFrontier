# Every blow-up of a critical 17-vertex Ramsey(3,6) graph satisfies the Erdős bound

Let $D(G)$ be the minimum number of edges whose deletion makes $G$ bipartite, and write $m$ for its number of edges. Every graph mapping homomorphically to one of the seven triangle-free graphs of order 17 with independence number at most five satisfies
$$49D(G)\le 12m.$$
This holds for all assignments of nonnegative integer vertex multiplicities on the template and all choices of edges between adjacent classes. On 5$n$ vertices the inequality gives $D(G)\le n^2$ if $12m\le49n^2$. If this inequality on $m$ fails, the graph is above the middle density band and the published large-order density theorem, transferred to finite order, supplies the same conclusion. [Lean proof](../LeafBridge/CounterRamseyCover.lean) · [Density theorem](https://arxiv.org/abs/2103.14179)

The McKay catalogue contains seven representatives. Each has a spanning embedding into one of two maximal templates. The included permutations identify the vertex maps in the original catalogue order. The 85-vertex example in the Fourier moment test is a blow-up of the second template. [McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Source graph6 file](https://users.cecs.anu.edu.au/~bdm/data/r36_17.g6) · [85-vertex construction](binary_moment_obstruction.py)

| Template | Total cut multiplicity | Maximum monochromatic multiplicity per edge | Dual total edge weight | Smallest dual loss |
| --- | ---: | ---: | ---: | ---: |
| First | 82 | 20 | 82 | 20 |
| Second, used by the 85-vertex construction | 98 | 24 | 98 | 24 |

For the first template choose a cut from its multiset of 82 cuts uniformly. Every edge of any graph mapping to this template is monochromatic with probability at most $10/41$. The second template gives $12/49$ by the same argument. The minimum loss is bounded by the expected loss. The dual edge weights show both constants are sharp for an arbitrary distribution of cuts on the corresponding template, since all 65,536 cuts up to complementation lose at least the indicated dual weight. The dual edge weights need not factor as products of vertex weights.

Lean checks the finite upper certificates over all ordered vertex pairs and pulls the cut bound back along any edge-preserving labelling. The density-tail theorem is an explicit input in the all-density corollary. The catalogue classification is external. The independent Python checker verifies its SHA-256, the seven embeddings, both templates' maximality and independence bound, the multiplicities on every edge, and the exact weighted cut minima. Run `python3 -B TierA/Erdos23Search/counter_ramsey_cover.py` from the maths workspace. [Checker](counter_ramsey_cover.py) · [Integer certificates](counter_ramsey_cover.json)
