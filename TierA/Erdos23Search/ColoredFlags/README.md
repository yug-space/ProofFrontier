# Optimal cuts in the 95-edge case

Suppose a maximal triangle-free graph on 25 vertices has 95 edges, maximum degree at most 11 and a maximum cut with 69 crossing edges. Assume also that for every edge `uv`, the subgraph induced by `N(u) ∪ N(v)` has at most 43 edges. Then **each side of every maximum cut has at least eight vertices**. A side of size eight has at most three internal edges. The latter bound improves the degree-sum bound of nine.

These hypotheses hold for a maximal 95-edge counterexample in the remaining class of the Erdős 23 reduction. The global bound of Balogh, Clemen and Lidický, Theorem 2(a), applied to uniform blow-ups, gives a loss of at most `floor(625 / 23.5) = 26`. Thus a counterexample at this order has an optimal cut leaving exactly 26 monochromatic edges. The maximum-degree and edge-neighborhood hypotheses occur in the existing reduction. Other cut sizes and edge counts remain open in this computation. [Residual class in Lean](../../Erdos23Reduction.lean) · [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179)

## Checking the certificates

```sh
python3 TierA/Erdos23Search/ColoredFlags/check.py
```

The checker uses Python 3.10 or later and the standard library. It regenerates all 1,031 isomorphism classes of red/blue triangle-free graphs on six vertices by adding vertices with independent neighborhoods. The two colors are distinguished. It reads integer multipliers and recoloring policies from `duals.json.gz` and checks eleven separate positive linear combinations on all 1,031 states. A numerical linear program supplied candidate multipliers. The checker uses exact integer arithmetic. [Checker](check.py) · [Certificates](duals.json.gz)

Color the sides of the maximum cut red and blue. Write `k` for the size of the red side and `t` for its number of edges. The degree sum on red is `69 + 2t ≤ 11k`, so `k ≥ 7`. At `k = 7` the checker rules out all five values `0 ≤ t ≤ 4`. At `k = 8` it rules out all six values `4 ≤ t ≤ 9`. Either side can be designated red.

## Why positivity rules out a cut

The coordinates of a graph are the probabilities of each induced colored six-vertex state in a uniform six-set. These numbers are nonnegative and sum to one. Each certificate combines rows whose expected values are zero or nonpositive. Equality rows allow signed multipliers, and inequality rows require nonnegative multipliers. A coefficient strictly greater than zero on every state makes the expected value of the combination strictly positive, a contradiction.

For a fixed root set of size `r`, complete it to a six-set by drawing `6-r` further vertices uniformly. An observed edge with zero, one or two endpoints outside the roots estimates its contribution to the full graph with the respective inverse inclusion factors `1`, `(25-r)/(6-r)` and `(25-r)(24-r)/((6-r)(5-r))`. Only the first two factors are needed for five roots. The checker sums each row over all choices of roots in the six-set, grouping roots by their colored isomorphism type and any marked subset. These sums multiply the corresponding conditional expectations by a positive factor. Roots with different canonical labelings are treated consistently by summing over all minimizing labelings for each recoloring policy.

| Row | Quantity whose conditional expectation is zero or nonpositive |
| --- | --- |
| `redCount`, `edgeCount`, `monoCount`, `redEdgeCount` | Estimated red side size, edge count, monochromatic count and red edge count minus `k`, 95, 26 and `t` respectively. |
| `integerMoment` | For a labeled four-vertex root, assign integer weights to the remaining vertices according to their old color and their root adjacency mask. Their weight sum `X` is integral, so `−(X−j)(X−j−1) ≤ 0` for each integer `j`. |
| `flip` | Old monochromatic count minus the count obtained by flipping a marked subset of five roots. Optimality makes this nonpositive for each occurrence. |
| `recolor` | The same difference for a coloring determined by up to four labeled roots. Roots receive specified colors. Every other vertex receives a color determined by its old color and its adjacency mask to the roots. |
| `degree` | Degree of a marked vertex minus 11. |
| `saturated` | One minus the number of common neighbors of a marked nonadjacent pair. Maximal triangle-freeness gives at least one common neighbor. |
| `neighborhood` | Edges touching the neighborhood of a marked vertex minus 69. Triangle-freeness makes the neighborhood independent, so these edges cross its cut. |
| `edgeUnion` | Edges induced on the union of the neighborhoods of two marked adjacent vertices minus 43. |

For `integerMoment`, draw two additional vertices with weights `a, b`. The unbiased estimators of `2X` and `2X²` are `21(a+b)` and `21(a²+b²)+840ab`. For each of the 21 individual terms in `X²` the inclusion probability is `2/21`. For each unordered pair it is `1/210`, and its two ordered terms both contribute.

The six-set estimator, the integer combination and the cut-size conclusions are currently checked by Python. The repository's Lean reduction supplies the displayed structural hypotheses.
