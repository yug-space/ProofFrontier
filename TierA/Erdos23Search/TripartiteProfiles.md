# Vertex transversals and three-colorable graphs

Let $D(G)$ be the minimum number of edges whose removal makes $G$ bipartite. An odd-cycle transversal is a set of **vertices** whose removal makes the remainder bipartite. The two operations play different roles in the following results.

| Hypothesis on a triangle-free graph of order $5n$ | Conclusion | External input |
| --- | --- | --- |
| An odd-cycle transversal has at most $2n/3$ vertices | $D(G)\le n^2$ | None |
| An odd-cycle transversal has at most four vertices | $D(G)\le n^2$ | Published density tails for the small orders |
| The graph maps into a triangle-free graph with a three-vertex transversal | $D(G)\le n^2$, including arbitrary blowups of the target | Published density tails |
| The graph maps into a triangle-free graph with a four-vertex transversal in which each of the four has a neighbor among the other three | Same bound for all such mappings | Published density tails |

[Transversal-size proof](../LeafBridge/TransversalMass.lean) · [Homomorphism theorem](../LeafBridge/OddTransversal.lean) · [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179)

## Why four vertices suffice

Write $N=5n$. If the maximum degree is at least $3n$, put the neighborhood of such a vertex on one side of the cut. This is an independent set, and its complement has at most $2n$ vertices. Mantel's theorem bounds the edges inside the complement by $n^2$. Otherwise fix a bipartition away from a vertex transversal $S$ and color each vertex of $S$ by an independent fair coin. Every edge touching $S$ is monochromatic with probability one half. Thus $D(G)\le |S|\Delta/2$, which suffices when $3|S|\le 2n$. The argument works for arbitrary nonnegative vertex weights if the transversal carries at most $2/15$ of the total mass. [Weighted and finite degree bounds](../LeafBridge/TransversalMass.lean)

For a transversal of four vertices this handles $n\ge6$. For the smaller orders, label the exceptional vertices and record each remaining vertex's shore and subset of neighbors among the four. Adjacent vertices on opposite shores have disjoint subsets, and each subset is independent in the four-vertex base. The seven isomorphism types of triangle-free bases admit cut distributions with worst per-edge loss at most $25/97$. Thus $97D(G)\le25|E(G)|$. In the remaining density interval the published theorem gives the upper cutoff $800|E(G)|<3197n^2$. If $D(G)\ge n^2+1$, these two inequalities imply $77600<2325n^2$, impossible for $n\le5$. The four-vertex result here concerns four actual vertices. The mapping result above gives the stated stronger conclusion for entire vertex classes. [Kernel-checked templates](../LeafBridge/OddTransversal.lean)

A stability refinement raises the sufficient transversal mass from $2/15$ to $8/59$ for general normalized weights. At a strictly violating positive weighted optimum, every vertex transversal must have mass greater than $4/25$. These statements use the location of the weighting explicitly. [Stability and optimum restrictions](../LeafBridge/TransversalSharpen.lean) · [Counterexamples to the two simple cut estimates](TransversalThreshold.md)

## An exact reduction for all three-colorable graphs

In one class of a proper three-coloring, two vertices conflict when a walk of three edges joins them. If this conflict graph admits $k$ colors, use them as block labels. An outside vertex records the subset of blocks adjacent to it. Adjacent outside vertices on opposite shores cannot share a block. The original graph therefore maps to the following triangle-free graph $T_k$ with $k+2^{k+1}$ vertices.

* There are $k$ independent anchor vertices, one for each block.
* Each of two independent shores has one vertex for every subset of anchors. It is adjacent to the anchors in the subset.
* Opposite-shore vertices are adjacent exactly when their subsets are disjoint.

Every finite three-colorable triangle-free graph has such a representation, since assigning distinct labels in one class suffices. Conversely, each $T_k$ is triangle-free and three-colorable. Lean proves that the weighted conjecture for all three-colorable graphs is equivalent to the weighted bound on all $T_k$. [Universal equivalence](../LeafBridge/TripartiteProfiles.lean)

| Blocks $k$ | Template vertices | Edges | Optimal universal per-edge loss |
| ---: | ---: | ---: | ---: |
| 2 | 10 | 17 | $1/5$ |
| 3 | 19 | 51 | $1/4$ |
| 4 | 36 | 145 | $25/97$ |
| 5 | 69 | 403 | $241/881$ |

For two blocks, the one-fifth bound and the neighborhood cut prove the original inequality for all normalized weights without external inputs. For three blocks, the quarter bound and the published density theorem suffice. For four blocks, $25/97$ certifies every weighting of ordered density $d\le194/625=0.3104$. The uniform fraction is optimal, but the original problem permits the cut to depend on vertex weights. The Python replay checks the upper and lower certificates in every row. Lean also checks the upper certificates for $k=2,3,4$. [Formal bounds](../LeafBridge/TripartiteProfiles.lean) · [Exact certificates](TripartiteProfiles.json)

To replay the table, run the following command from the maths root. It uses the Python standard library.

```sh
python3 -B TierA/Erdos23Search/TripartiteProfiles.py
```

For each upper certificate, the checker reads an integer cut mixture and tests every edge. For the matching lower bound, it assigns a nonnegative rational price to each edge. It fixes each possible binary assignment on the anchors up to global color reversal and reverses the binary labels on one remaining shore. Every surviving cross edge then charges label disagreement, and anchor incidences give terminal costs. A minimum network cut computes the exact best completion. The checker verifies that its loss fraction equals the claimed upper bound. This dual uses arbitrary edge prices. Its role is to establish optimality of a fixed cut distribution.

An independent-set cut that adapts to the graph passed the full in-band three-colorable catalogues at orders 17 and 18. A 50-vertex example defeats all cuts that keep even one class of a proper three-coloring on one side. [Independent-set bound and census](ThreeColorCuts.md) · [Exact obstruction](ThreeColorSearch.md)
