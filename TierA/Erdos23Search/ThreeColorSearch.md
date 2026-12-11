# Pinning one color in triangle-free three-colorable graphs

A triangle-free graph on 42 vertices has a cut losing just 28 edges. Every cut that keeps **any one color class of any proper three-coloring** on one shore loses at least 71 edges. Erdős's bound here is 70 edges. Allowing the other two classes to split arbitrarily therefore fails even after optimizing the proper coloring.

| Blowup order | Edges | Ordered density | Erdős integer bound | Best unrestricted cut loss | Pin one class | Fix two classes oppositely | Merge two classes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 42 | 281 | 281/882 | 70 | 28 | 71 | 71 | 85 |
| 50 | 380 | 38/125 | 100 | 30 | 101 | 101 | 116 |

The base graph has 11 vertices. Its graph6 string is <code>J?&#96;F?|wlF_?</code>. Replace each vertex by an independent set of the stated size and each base edge by a complete bipartite graph. In vertex order 0 through 10 the 42-vertex weights are `4,8,1,1,8,5,1,1,5,7,1`. All base edges appear once in [ThreeColorBarrier.lean](../LeafBridge/ThreeColorBarrier.lean).

## Why a coloring forces a costly cut

On the six-cycle with vertices 0, 4, 8, 1, 5, 9 in that order, every proper three-coloring gives the same color to opposite vertices. Its three opposite pairs have distinct colors. A pinned color therefore pins one opposite pair. On the 42-vertex weighting, even the weaker requirement that the ends of any one of those pairs share a shore costs at least 71. A proper coloring and a cut attain 71. The unrestricted optimum is 28. Lean verifies these statements on weighted types and on the ordinary graphs of 42 and 50 vertices. [Forced antipodes](../LeafBridge/PrismSeparation.lean) and [exact weighted minima](../LeafBridge/ThreeColorBarrier.lean).

These minima also hold for individual colorings and cuts of all 42 clones. Given any such coloring and cut, sample one vertex independently and uniformly from each twin class and inherit *both* its colors. Adjacent types remain properly colored, and any pinned color remains pinned. The expected weighted loss on the 11 sampled types equals the loss in the blowup, by summing over all base edges. Thus some coloring and cut of the types do at least as well as the clone choices. Lifting the best type choices to the clones proves equality. Lean proves a deterministic version that chooses original representatives at no extra cost for every binary cut and every positive integer multiplicity. [Representative rounding](../LeafBridge/IntegralBlowup.lean). The argument works for two fixed opposite classes and for merging classes as well. Each sample of this base uses all three colors.

## A sharp density envelope

Write `d = 2m/n²` for ordered density. Merging the pair of color classes with the fewest edges between them loses at most `m/3 = dn²/6` edges. Even when only one class must stay on a shore, this upper bound is sharp as a limit at every ordered density between 0 and 1/3 inclusive.

Give alternate vertices of the forced six-cycle masses a and b with 3(a+b)=1. Give the remaining five types positive mass tending to zero, then normalize. The density tends to 12ab. Every pinned pair lies at the ends of two edge-disjoint paths of length three in the cycle. Equal endpoint shores force a lost edge on each path. Every cycle edge has limiting mass ab, so pinned loss is at least 2ab in the limit. Since 12ab runs through [0,1/3], this matches the merging upper bound d/6. Rational approximation and integer blowups give ordinary simple graph sequences. At d=0, use small positive a tending to zero as well. These are limiting densities. The 42- and 50-vertex rows give finite strict failures.

The one-class method alone therefore cannot give a uniform improvement over merging in this density range. Its density-only bound reaches 1/25 exactly at d=6/25. The construction concentrates weight on a bipartite subgraph, so its unrestricted optimum tends to zero. It leaves open the possibility of stronger bounds at a weighting that maximizes unrestricted loss.

## An integer family and exact replay

On the six-cycle in the order above use alternating sizes k and 2k. Give each of the other five types size one. The order is 9k+5, and the number of edges is 12k²+15k+5. For k≥1 the exact pinned and fixed-opposite minima are 4k²+1, and the merged minimum is 4k²+3k+1. For k≥2 the unrestricted optimum is 5k+5. The pinned minimum exceeds (9k+5)²/25 for every integer k≥5. The second table row takes k=5.

From this directory, run

```sh
python3 ThreeColorSearch.py --self-test
python3 ThreeColorSearch.py
python3 ThreeColorSearch.py --weights 5,10,1,1,10,5,1,1,5,10,1
```

The first command checks every proper color partition and all 1,024 binary cuts up to reversal. For the parametric family it compares each candidate loss polynomial with the claimed minimum after substituting k=k₀+t, checking its three coefficients are nonnegative and that a cut realizes equality. The other commands print color and cut certificates. Bit i of a mask gives the shore of vertex i.

The script independently solves the one-class problem by integer maximum flow. With A fixed and B,C free, reverse the binary label on C. Each B–C edge then contributes a cut capacity. Edges to A give source capacities on B and sink capacities on C. Minimizing over all proper colorings and choices of A gives the same optimum as direct enumeration. For two classes fixed on opposite shores, each free vertex chooses the cheaper of its two fixed-class neighbor masses independently.
