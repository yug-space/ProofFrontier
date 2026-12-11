# Two nonadjacent vertices in Erdős #23

Fix a finite triangle-free graph, two nonadjacent vertices, the weights on all other vertices, and a total weight to divide between the pair. At either endpoint of the division one vertex disappears from the support. In a counterexample of least weighted order, each endpoint admits a cut within the Erdős budget. The problem is to control which cuts work between the endpoints.

Let A(c) and B(c) be the costs of cut c at the two endpoints. Every edge has at most one varying endpoint, so its cost is affine in the split. For every split to admit a cut of cost at most K, it is necessary and sufficient that a single probability mixture of at most two cuts have expected cost at most K at both endpoints. The unrestricted finite conjecture is equivalent to this condition for all such pairs and normalized weights. The proof uses saturation to select a positive weighted counterexample with a nonedge if the finite conjecture fails. [Lean reduction](../LeafBridge/IndependentPairTransfer.lean) · [Finite minimax proof](../LeafBridge/IndependentPairMinimax.lean) · [Interpolation identities](../LeafBridge/CutInterpolation.lean)

There is also a test involving only products. If a cut works at both endpoints, it certifies every split. Otherwise choose a cut c within budget at A and a cut d within budget at B. A mixture of these two works exactly when

$$
(A(d)-K)(B(c)-K)\;\le\;(K-A(c))(K-B(d)).
$$

A least-order obstruction would have both kinds of endpoint cut on **every** nonedge, and the displayed inequality would fail strictly for **every** choice of c and d. This is the remaining combinatorial question. The product inequality uses the same units for all four terms. The formal development uses ordered edges and K = 2/25 for total vertex weight one. The computation counts each edge once and compares its cost to the square of the total weight divided by 25.

For an adjacent pair the varying edge contributes a concave quadratic to the loss of each fixed cut. Its strict over-budget set on the split interval is convex. If every split admits some good cut, the entire family of over-budget intervals has empty intersection. Helly's theorem on the real line gives two of these intervals with empty intersection. Thus even for adjacent vertices, two fixed cuts suffice if at each split we may choose the cheaper of them. The endpoint expectation test above uses the extra affine structure of a nonedge. [Lean proof for arbitrary vertex pairs](../LeafBridge/PairHelly.lean)

## Exact computation

For a fixed coloring of the other vertices, let R be its internal loss. For each exceptional vertex take the smaller of its neighbor masses on the two sides, obtaining u and v. These are attained simultaneously because the exceptional vertices are nonadjacent. The cost after optimal reinsertion with exceptional weights x and y is R + ux + vy. Enumerating the retained colorings up to complement gives every affine function needed. For fixed x+y the lower convex hull of the two endpoint costs gives the two cuts for the upper bound and a worst split for the matching lower bound.

The free-mass mode also optimizes over every nonnegative value s = x+y. For a fixed s a single cut or a mixture balancing its two slopes gives the minimax value. Each such choice gives a line in s. On every interval where the lower envelope is a+ms, its normalized value is (a+ms)/(H+s)², where H is the total weight of the other vertices. Its derivative has the sign of mH−2a−ms, so the interval endpoints and any interior stationary point suffice. The winning fixed-mass instance is replayed independently using its full set of cut costs. In fixed-mass mode the middle-density option clips the interval using the affine total edge mass. [Harness](IndependentPairTransfer.py) · [Shared envelope calculation](TriplePentagonTransfer.py)

A unit-weight pentagon reaches 1/25 exactly when two nonadjacent unit masses are split equally. At both endpoints the graph on the positive support is bipartite. Thus zero-cost endpoint optima can coexist with a strictly positive optimal cost in the interior.

The three archived maximal triangle-free graphs are existing obstructions to a single distribution controlling every edge. Exhaustive replay gives the following worst unrestricted cut losses divided by squared total weight. The backgrounds are unit weights, and each maximum ranges over all nonedges as well as the indicated exceptional weights. Prior work in the repository already supplied middle-band bounds for arbitrary weights on these hosts. [Source graphs and prior certificates](CounterMTFBarrier.md)

| Catalogue order and line | Nonedges | Combined mass two | Both masses free |
|---|---:|---:|---:|
| 17, line 81,087 | 97 | 26/867 | 5/162 |
| 18, line 617,236 | 106 | 7/216 | 19/578 |
| 18, line 613,321 | 111 | 5/162 | 5/162 |

Run from the repository root.

```sh
python3 -B TierA/Erdos23Search/IndependentPairTransfer.py
python3 -B TierA/Erdos23Search/IndependentPairTransfer.py --free-mass --census
python3 -B TierA/Erdos23Search/IndependentPairTransfer.py --middle --census
```

An input JSON file may replace the default pentagon. It takes the keys `weights`, `edges` and `pair`. Use integer weights or rational strings, zero-based vertices and an unordered edge list with each edge once. Cut masks set bit i for vertices on side one. The split reported by the script gives the fraction of the total exceptional mass on the second vertex. Running time is exponential in the number of remaining vertices.


## Why the two cuts may need to be suboptimal at both endpoints

A maximal triangle-free graph on nine vertices already rules out restricting the mixture to cuts that minimize loss at either endpoint. Take weights `[6,7,10,6,10,5,6,6,1]` on vertices 0 through 8. Its edges are 02, 13, 23, 05, 15, 06, 16, 46, 37, 47, 57, 28, 48, and 58. Transfer the combined weight 20 between the nonadjacent vertices 4 and 2. The ordered density stays at 344/1083 throughout, strictly between 0.2486 and 0.3197.

With all 20 units on vertex 4, the minimum unordered loss is 71. Among the cuts realizing this minimum, the least cost at the other endpoint is 191. Reversing the endpoints gives the same two numbers. Consequently every cut minimizing either endpoint costs at least 131 at the midpoint. Every probability mixture supported on those cuts has the same lower bound. The Erdős budget there is 3249/25. A single cut with vertices 0, 3, 4, and 5 on one side costs 72 and 92 at the two endpoints, certifying the entire interval.

An eight-vertex example has endpoint profiles (28,76) and (76,28), constant density 23/72, and a midpoint budget of 1296/25. One cut costs 32 at both endpoints. The Lean kernel checks the eight-vertex example. The Python replay enumerates every raw cut of the graphs on five, eight, nine, and eleven vertices, including the arbitrary color of the zero-weight terminal at an endpoint. It independently cross-checks the efficient endpoint profiles against `cut_rows`. [Lean certificate](../LeafBridge/EndpointMinimizerBarrier.lean) · [Exact replay](EndpointMinimizerBarrier.py)
