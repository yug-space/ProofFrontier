# Which cuts occur individually?

In the three-cut construction two disjoint independent sets $S,T$ receive opposite three-bit labels. At coordinate $h$, vertices of $S$ are false, vertices of $T$ are true, and each remaining vertex is true exactly when its residual color is $h$.

**With a free proper three-coloring of the residual graph, a proposed true shore $X$ occurs exactly when $G[X]$ is bipartite and its complement is three-colorable.** On a globally three-colorable graph an unoriented cut therefore occurs exactly when one of its shores is bipartite.

Indeed, $X$ is the union of $T$ and the residual class $h$, both independent. Its complement partitions into $S$ and the other two residual classes. Conversely, given those two colorings, use one of the two classes of $X$ as $T$, and one of the three classes of its complement as $S$. Color the rest of $X$ by $h$ and the remaining two classes by the other colors.

**For any fixed globally proper coloring, $X$ occurs exactly when removing some color class $C$ from $X$ leaves an independent set.** Necessity follows because $X$ outside $C$ must lie in $T$. For sufficiency take $T=X\setminus C$ and $S=C\setminus X$. One can optimize this test over every global proper coloring and both orientations. Lean verifies both characterizations and the xor bit table used to identify the true shore. [Formal equivalences](../LeafBridge/IndividualPair.lean).

## An optimum cut can require odd cycles on both shores

Give each vertex of a six-cycle five clones. Add two ordinary five-cycles. Attach every vertex of each five-cycle to one heavy type on the opposite designated shore. In cyclic order on each five-cycle use the three heavy types on that shore with parent indices $0,1,0,1,2$. The types sharing a parent are independent. The resulting graph is triangle-free and three-colorable.

The graph has 40 vertices, 210 edges and ordered density $21/80$. The alternating cut of the heavy cycle, with every attachment edge crossed, puts one entire light pentagon on each shore. It loses 10 edges. Any type cut failing to cross a heavy cycle edge loses at least 25. With the six heavy types alternating, moving a light vertex away from its designated shore loses five attachment edges and saves at most two pentagon edges. Thus the optimum is unique up to reversal. The best individual residual-coordinate cut loses 13, achieved by moving one light vertex. Both quantities lie below the conjectured target of 64.

The replay counts 32,768 type cuts up to reversal. Of these, 31,678 have a bipartite shore and 31,633 are achievable individual coordinates using some globally proper coloring. Each of the two equivalences above is independently compared with direct coordinate construction on small graphs.

## A joint obstruction for the two numerical tests

On the 16-type graph6 template `OpOZKpOIKG_YIJ@SI?KCD`, use the multiplicities

```text
99,94,8,94,8,99,94,94,101,43,103,100,45,1,1,1
```

This triangle-free graph has 985 vertices and 146,494 edges. Its ordered density $292988/970225$ lies strictly between $0.2486$ and $0.3197$. It has a unique proper three-coloring up to palette permutations on its types.

| Quantity | Exact value |
|---|---:|
| Erdős target | 38,809 |
| Maximum independent-pair surplus | 29,989 |
| Best three-cut average | 38,835 |
| Best merge over all globally proper colorings | 45,242 |
| Best global individual coordinate | 28,596 |
| Best residual individual coordinate | 28,520 |
| True unrestricted minimum | 28,520 |

Thus combining the optimized average with the best globally proper merge still misses by 26 edges. Choosing the best individual coordinate succeeds on this graph. It attains the unrestricted optimum when residual colors are allowed.

The graph was obtained by splitting type 9 of the [Petersen-based pair obstruction](PairSurplusSearch.md) into types 9 and 12 with identical core neighbors. Three auxiliary vertices 13, 14, 15 form a path. Their core neighborhoods are respectively $\{5,7,9\}$, $\{1,3\}$, $\{0,6,12\}$. These attachments force the split twins to have different colors in every proper coloring. An initial continuous search suggested weights, and the displayed strictly positive integer weighting is the exact certificate.

All minima and maxima on types transfer to the ordinary blowup. Each permissible clone cut has a coloring, partition or bipartite-shore certificate that can be restricted to arbitrarily sampled representatives. Choosing one clone independently per type preserves those constraints, and the expected weighted cut loss equals the original clone loss. For maximum surplus apply the same identity to pair membership. Conversely any choice on types lifts to every clone.

Run `python3 IndividualPairSearch.py` from this directory. It uses integer arithmetic, enumerates all 124,535 disjoint pairs of independent type sets on the 985-vertex witness, and verifies the optimum against every binary cut up to reversal. [Exact replay](IndividualPairSearch.py) · [Three-cut average](../LeafBridge/ThreeColorCuts.lean)
