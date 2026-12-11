# Cut covers for separator sets of size five

Every universal template in this census admits a distribution on cuts that leaves each edge monochromatic with probability at most 1/4. The constant is sharp. It gives the same bound for any graph mapping to one of the templates and for all nonnegative real vertex weights. The graph-level proof constructs the map whenever five vertices can be chosen so that each remaining vertex has at least two neighbors among them. It applies to any finite order and to all nonnegative real weights. [Graph-level theorem](../LeafBridge/SeparatorProfiles.lean)

The base consists of five vertices with a triangle-free graph $D$. Each independent subset $S$ of at least two base vertices contributes one outer vertex adjacent to the members of $S$. Two outer vertices are adjacent exactly when their profiles are disjoint. A base edge is bit $j(j-1)/2+i$ for $i<j$. In Lean the outer vertex of mask $m$ is $5+m$, and invalid masks are isolated.

| Base code | Base edges | Active vertices | Template edges | Optimal per-edge loss |
|---:|---:|---:|---:|---:|
| 0 | 0 | 31 | 100 | 1/4 |
| 1 | 1 | 23 | 66 | 1/4 |
| 3 | 2 | 19 | 49 | 3/13 |
| 11 | 3 | 17 | 40 | 2/9 |
| 12 | 2 | 17 | 44 | 4/17 |
| 13 | 3 | 15 | 35 | 1/5 |
| 30 | 4 | 13 | 29 | 1/5 |
| 75 | 4 | 16 | 35 | 1/5 |
| 76 | 3 | 14 | 33 | 3/13 |
| 77 | 4 | 13 | 28 | 1/5 |
| 86 | 4 | 12 | 26 | 1/5 |
| 94 | 5 | 11 | 23 | 1/5 |
| 222 | 6 | 10 | 21 | 0 |
| 236 | 5 | 10 | 20 | 1/5 |

## What this excludes from Erdős #23

Given the five chosen vertices, label every outside vertex by the set of its neighbors among the five. Each label is independent in the base graph. Adjacent outside vertices have disjoint labels, since a shared base neighbor would make a triangle. These facts construct a homomorphism into the corresponding template. The quarter cover and the published density tails then give the conjectured bound. The Lean theorem gives the original finite conclusion. On $5n$ vertices there is a bipartite subgraph obtained by deleting at most $n^2$ edges. The density tails enter as an explicit hypothesis. [Lean proof](../LeafBridge/SeparatorProfiles.lean) · [Published density theorem](https://arxiv.org/abs/2103.14179)

There is also a bound when the five vertices cover only part of the graph. Keep the base and the outside vertices with at least two neighbors in it. Let $h$ be the ordered weighted edge mass lost on removing the other vertices, $d$ the original ordered edge density, and $b$ the best cut's ordered loss. Extending a good cut by independently coloring the removed vertices gives $4b\le d+h$. On weights summing to one, *every* choice of five vertices in a strict counterexample must therefore leave $h>8/25-d$. Neither this estimate nor the quarter cover uses the published density theorem. [Extension and margin](../LeafBridge/SeparatorProfiles.lean)

A maximal triangle-free graph has distance at most two between distinct vertices. If deleting five vertices leaves two parts with no edges between them, each containing an edge, every outside vertex has two distinct neighbors among the five. The two length-two paths to the ends of the opposite edge must pass through distinct separator vertices. With at most four deleted vertices, the four pairs of endpoints force four distinct common neighbors. The resulting incidence patterns map into the Clebsch graph and give the stronger one-fifth cover. Thus separating two parts that both contain an edge in a saturated weighted counterexample requires at least six deleted vertices, using the density tails for the five-vertex case. [Four vertices](../LeafBridge/SeparatorFour.lean) · [Five vertices](../LeafBridge/SeparatorProfiles.lean)

## How much of the original problem is in the six-vertex case?

Solving the ordinary, unweighted conjecture for all saturated graphs with a single edge on one shore and exactly six separator vertices would prove it for **every three-colorable triangle-free graph**. More generally, $2k$ separator vertices suffice to encode a $k$-colorable instance. Allowing every $k$ makes this single-edge-shore version equivalent in Lean to the original all-orders conjecture. This reduction uses no published density theorem. [Finite equivalence](../LeafBridge/SeparatorLift.lean)

Start with the input graph on the first shore and an edge $ab$ on the other. For each color class add two vertices adjacent to that whole class, one joined to $a$ and the other to $b$. This is triangle-free because each color class is independent. Every original vertex now has a two-step path to each of $a$ and $b$. Completing the graph to a maximal triangle-free graph therefore preserves the separation. For real weights, concentrating all mass on the input graph suffices. For the finite version, first blow up the input uniformly and add a fixed number of extra vertices so the final order is divisible by five. A strict violation on the original graph grows quadratically in the blow-up factor. The extra vertices increase the deletion allowance only linearly. [Construction and bounds](../LeafBridge/SeparatorLift.lean)

A 3,010-vertex triangle-free graph realizes this six-vertex separation with a single edge on one shore. Every cut loses more than one quarter of its edges, and an explicit cut still meets the Erdős bound. [Six-vertex counterexample to the relative bound](SeparatorSixHoffman.md)

## Verification

The Python replay enumerates all 1,024 base codes and all 120 permutations of the five base vertices. For each triangle-free representative, it verifies matching rational upper and lower bounds. Each primal cut is averaged over the automorphisms of its base. The dual assigns nonnegative integer weights to edge orbits. To find its exact minimum, the checker enumerates every coloring of the base vertices and the size-two profiles, modulo global color reversal. Profiles with at least three vertices form an independent set, so each can be colored to minimize its own contribution.

For example, the empty-base dual has total weight 480 and minimum monochromatic edge weight 120. Its edge weights are 9 on base-to-pair incidences, 6 on base-to-triple incidences, 4 on disjoint pairs, and 6 on disjoint pair–triple profiles. All remaining edges have zero weight. Thus even one of the fourteen templates prevents a universal 1/5 certificate.

From the repository root, run the following command. The replay uses Python's standard library and the supplied rational certificates.

```sh
python3 TierA/Erdos23Search/SeparatorFiveTemplates.py
```

The optional `--generate` flag uses NumPy and SciPy to rediscover the certificates. The floating-point solver proposes candidate distributions. The integer replay checks each result before writing it.

The Lean module checks the common 1/4 upper bound for all labeled bases. It verifies the permutation tables and the canonical cut mixtures by kernel reduction. The exact individual optima in the table are verified by the independent Python replay. [Lean proof](../LeafBridge/SeparatorFiveTemplates.lean) · [Template definitions](../LeafBridge/SeparatorFiveTypes.lean) · [Certificates](SeparatorFiveTemplates.json) · [Exact replay](SeparatorFiveTemplates.py)
