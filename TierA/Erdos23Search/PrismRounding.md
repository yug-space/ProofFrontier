# Balanced cuts, exact optimization and Erdős #23

Erdős asks whether every triangle-free graph on $N=5n$ vertices has a cut missing at most $n^2$ edges. The general case remains open. The following results concern a proposed construction of five candidate cuts and a separate family for which the conjectured bound follows. The ordered notation used below counts each edge twice. [Problem and exact Lean statement](https://lefttosolve.com/p/Erdos23.erdos_23) · [Literature review](../Erdos23Research.md)

## An exact search on each input graph

Give each vertex weight $w_i$, put $x_i$ of it on the first shore, and put the rest on the second. Give the two fragments four-valued labels $l_i,r_i$. An edge block fails if its labels coincide on the same shore or differ across shores. The defect is the sum of the weights of failed blocks. Balance means each shore gets half the total weight.

Fix the labels and the first-shore mass. Between two nonadjacent vertices, transfer mass from one to the other while keeping their total fixed. The defect varies linearly, so at least one endpoint of the feasible interval has no greater defect. Each such move removes a divided vertex. Compactness and iteration give a global minimum whose divided vertices form a clique. In a triangle-free graph there are at most two, and if there are two they are adjacent. Taking the minimum over the finitely many label pairs preserves the conclusion. [Rounding proof](../LeafBridge/PrismRounding.lean)

For adjacent divided vertices, all remaining masses are fixed and their mutual contribution is quadratic. The optimizer below enumerates the whole vertices, evaluates each segment at its endpoints and its interior stationary point when applicable, and returns the exact rational optimum for the supplied labels. It also handles zero masses and isolated vertices. Lean proves that integer capacities always admit a balanced minimum on the quarter grid, including when the total mass is odd. The number of whole-vertex assignments grows exponentially. For example, on a single edge and an isolated vertex, with all three weights equal to one and both shores carrying the labels $(0,1,0)$, the optimum unordered defect is $3/8$. A minimizing allocation is $(3/4,3/4,0)$. Every half-integer allocation costs at least $1/2$. Here the labels are fixed. [Optimizer](PrismOptimizer.py) · [Denominator theorem](../LeafBridge/PrismGrid.lean)

```sh
python3 -B TierA/Erdos23Search/PrismOptimizer.py 'B_' 1,1,1 0,1,0 0,1,0
python3 -B TierA/Erdos23Search/TwoSplitPrism.py
```

Allowing the labels to vary still leaves examples that need two divided vertices. On the 14-vertex uniform example, all 3,432 bisections have unordered defect at least one for any number of labels. A four-label split divides the endpoints of a single edge and costs $1/2$. For arbitrary weights the extra unordered cost of insisting on at most one divided vertex is at most $\tfrac12\max_i w_i^2$, so the uniform example attains the largest possible gap in these units. [Examples and exact checks](TwoSplitPrism.md) · [Rounding loss](../LeafBridge/PrismGap.lean)

## What a smallest counterexample would require

Normalize the weights to sum to one. Write $b$ for the minimum ordered monochromatic edge mass, $d$ for ordered density and $e$ for ordered prism defect. At a hypothetical smallest weighted obstruction, $b>2/25$. For every balanced split and every pair of four-label assignments,

$$
5b \le d+2e+2/25.
$$

Giving the neighborhoods of two adjacent vertices opposite colors and rounding the remaining vertices gives $4b\le(1-w_u-w_v)^2$. Hence the divided clique in a rounded optimum has mass strictly below $1/2$. Both shores omit a vertex. Minimality bounds the ordered cut loss on each shore by $1/50$. Substituting these bounds in the five-cut inequality proves the display. This improves the previous lower bound on $d+2e$ by $b-2/25$. A proof of the full conjecture would follow if every possible obstruction admitted a balanced split with $d+2e\le8/25$. We do not have that existence theorem. [Edge bound](../LeafBridge/EdgePivot.lean) · [Minimal obstruction theorem](../LeafBridge/PrismMinimal.lean)

## Unequal shores overcome the 14-vertex obstruction

At any weighting maximizing the minimum cut loss on its graph, normalizing a shore of mass $s$ bounds its ordered loss by $s^2b$. Applying this to both shores in the five-cut inequality gives a necessary condition for a peak with $b>2/25$. Every labeling must satisfy

$$
d + 2e + \frac{8}{25}(s-1/2)^2 > \frac{8}{25}.
$$

The balanced search on the uniform 14-vertex graph bottoms out at $16/49>8/25$. Take vertices 0, 1, 6, 7, 8 and 12 as the first shore. In vertex order from 0 to 13 use labels $(0,2,0,2,2,0,0,2,1,1,3,1,0,1)$. All 31 edges satisfy their label conditions. With $s=6/14$ and $e=0$, the left side is $779/2450<8/25$. Thus the unequal-shore certificate passes on exactly the weighting that defeated every balanced certificate. The remaining existence problem is to find such a certificate, or another adequate cut bound, at every possible minimal obstruction. [Lean reduction](../LeafBridge/PrismImbalance.lean) · [Graph and labels](../LeafBridge/TwoSplitPrism.lean)

Joint optimization of the defect and the imbalance penalty admits an optimum with at most one divided vertex, even on graphs with triangles. On integer weights a quarter grid suffices. The exact joint solver optimizes over both label maps as well. Its optimum is $779/2450$ on the uniform 14-vertex graph and $11018/34225$ on the weighted Mycielski example. The latter exceeds $8/25$ by $66/34225$, so allowing unequal shores still fails on arbitrary weightings. It remains possible that a different construction works at every global maximum that strictly exceeds the conjectured threshold. [Lean proof](../LeafBridge/PrismFreeMass.lean) · [Exact solver and checks](FreePrismOptimizer.md)

## The five-chromatic obstruction family

The 23-vertex graph obtained by applying the Mycielski construction twice to the pentagon has 71 edges. A 37-vertex blow-up of this graph defeats the balanced four-label criterion when applied to arbitrary weights. Nevertheless, 51 distinct cuts, taken with integer multiplicities totaling 480, leave each template edge monochromatic at most 120 times. Every graph with a homomorphism to the template inherits this quarter bound for all nonnegative real weights. The published density-tail theorem then gives the conjectured $N^2/25$ bound throughout this family. The Lean theorem takes the published density result as an explicit hypothesis. Uniform mass on the base pentagon attains the target. [Lean certificates](../LeafBridge/MycielskiFive.lean) · [Density tails](https://arxiv.org/abs/2103.14179) · [Obstructing weighting](FractionalPrismBarrier.py)

The quarter is optimal as a simultaneous loss guarantee for all 71 edges. Independent edge weights of total 240 force every cut to miss weight at least 60. Fixing the apex color leaves 2,048 assignments on the original vertices. For each assignment the eleven shadows minimize independently. The verifier checks both certificates with integer arithmetic. In Šámal’s fractional covering terminology the optimal ratio of total cuts to minimum coverage is $4/3$. [Replay](MycielskiFive.py) · [Šámal on fractional covering by cuts](https://arxiv.org/abs/0911.2589)
