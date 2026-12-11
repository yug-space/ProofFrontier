# The two small pentagon-transversal cases

Let $G$ be a triangle-free graph on $N=5n$ vertices, and let the five vertices of a pentagon $P$ meet every odd cycle. For $N=10,15$, there is an explicit cut losing at most $n²$ edges. The proof uses the bipartite coloring outside $P$ only when fewer than $2n²$ edges join the pentagon to the rest. The dense case uses triangle-freeness alone.

## Low incidence

Each outside vertex has at most two pentagon neighbors because those neighbors form an independent subset of a five-cycle. Fix a proper cut outside $P$ and an alternating cut of $P$ losing one edge. Reverse one side's coloring if needed. With $C$ edges joining the two vertex sets the resulting cut loses at most $1+⌊C/2⌋$. This gives the target whenever $C<2n²$.

If $C≥2n²$, the total number of missing incidences relative to the maximum of two per outside vertex is at most $2(N-5)-2n²=2$ for both orders. The possibilities are all outside vertices having two neighbors, one singleton, two singletons, or one vertex with no pentagon neighbors.

## Dense incidence

Number the anchors cyclically. Every outside vertex with two pentagon neighbors has a unique type $i$, determined by its anchor neighbors $i-1,i+1$ modulo five. The core class of type $i$ includes anchor $i$. Core edges only join consecutive types. Equal or nonconsecutive types have a common pentagon neighbor, so an edge would give a triangle. This applies also if one endpoint is an anchor, by the prescribed adjacency to the pentagon.

Write $z_i$ for the number of outside double-neighbor vertices of type $i$ and $a_i=1+z_i$. One of five alternating type cuts, with the exceptional bits chosen freely, suffices. The cut leaving just the type pair $k,k+1$ on the same shore costs at most $a_k a_{k+1}$ on the core. Its smaller shore in the five-type template consists of $k+2,k+4$.

For an exceptional vertex with unique anchor neighbor $j$, the number of incident edges to core type $i$ is at most
$$[i=j]+z_i[j∉\{i-1,i+1\}].$$
Two singleton exceptions with the same anchor cannot be adjacent. If their anchors differ, the upper bound permits their edge. A blank exceptional vertex has no anchor neighbors and at most $z_i$ neighbors in core type $i$.

At order 15 a blank exception leaves nine double-neighbor vertices. If it sees eight or nine, its neighborhood is independent, and the complementary shore consists of the pentagon, the blank vertex and at most one further double. That shore loses at most $5+2=7$ edges. Otherwise, record the types of any two distinct nonneighbors among the nine doubles, decreasing the corresponding two neighbor caps by one each. The record may use the same type twice.

## Exact exhaustion

The rows below retain all five named anchor indices. The two singleton indices and the two omitted types are unordered pairs, including repetition. The enumeration lists every weak composition of the number of doubles into five types and considers every admissible exception placement. For each row it tests the five cuts and both binary assignments to every exceptional vertex.

| Order | Profile case | Rows | Largest minimum upper cost |
|---:|---|---:|---:|
| 10 | All double | 126 | 4 |
| 10 | One blank | 70 | 4 |
| 10 | One singleton | 350 | 3 |
| 10 | Two singletons | 525 | 4 |
| 15 | All double | 1,001 | 9 |
| 15 | One blank, two recorded nonneighbors | 4,950 | 9 |
| 15 | One singleton | 3,575 | 8 |
| 15 | Two singletons | 7,425 | 9 |

From this directory run `python3 SmallPentagonTransversal.py`. The five-dimensional arithmetic assertion is also stated in Lean as `SmallPentagonTransversal.bounded`. Its kernel proof enumerates all ordered indices, including the reversals of the two singleton and omitted indices. The argument above transfers the verified scores to ordinary edges. [Python replay](SmallPentagonTransversal.py) · [Lean score theorem](../LeafBridge/SmallPentagonTransversal.lean)


The Lean model `SmallPentagonLift.form_eq_score` proves that each candidate cut on the maximal template has exactly the listed score for arbitrary class sizes. It checks equality of the formal monomials in the five class-size variables. `SmallPentagonGraph.low` proves the low-incidence case on the source graph. `SmallPentagonGraph.deficit` proves the two-unit cap, and `SmallPentagonGraph.high_blank` gives the complementary neighborhood cut at order fifteen. [Template proof](../LeafBridge/SmallPentagonLift.lean) · [Incidence proofs](../LeafBridge/SmallPentagonGraph.lean)

The graph-level theorem `SmallPentagonMap.small` proves the deletion target on every triangle-free graph of order ten or fifteen with a pentagon whose removal leaves a bipartite graph. Its `placed` lemma maps the named anchors and exceptional vertices to the maximal template and pulls its cut back. The kernel proof uses only `propext`, `Classical.choice` and `Quot.sound`. Run `lake build --wfail SmallPentagonMap` from `TierA/LeafBridge`. [Graph-level proof](../LeafBridge/SmallPentagonMap.lean)
