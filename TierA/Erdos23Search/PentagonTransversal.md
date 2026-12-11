# A gap in the possible values of a global weighted maximum

The strongest current bound here is $b_G<51/1000$ whenever the graph has no pentagon. Coupled with pentagon insertion, this forces more than $N/49$ vertex-disjoint pentagons in every maximal packing of any finite counterexample to Erdős #23. [Transport argument and resulting packing bound](PentagonPacking.md)

Write $b_G$ for the largest minimum ordered monochromatic edge weight over all nonnegative vertex weightings of total mass one. A triangle-free graph either has $b_G<3/50$ or has $b_G\ge 2/25$. Thus no true graph-wide maximum lies in $[0.06,0.08)$. The two branches correspond to whether the graph contains a pentagon. [Gap and biased-cut bound](../LeafBridge/PentagonBias.lean) · [Pentagon concentration and second-neighborhood bound](../LeafBridge/PentagonTransversal.lean)

If a triangle-free graph contains a pentagon, put weight $1/5$ on each vertex of that cycle. Every binary cut loses at least one cycle edge, giving ordered loss at least $2/25$. In particular, the 37-vertex Mycielski weighting that defeats the four-label test cannot be a graph-wide maximizing weighting. Its ordered loss is $34/1369$, while the template contains a pentagon. [Exact Mycielski replay](FractionalPrismBarrier.py)

## A cut from the second neighborhood

For a root $r$, give its neighbors one color and all vertices reached by a two-edge walk the opposite color. In a triangle-free graph those two classes are disjoint. If the graph is also pentagon-free, each class is independent. Color vertices outside these two classes independently by fair coins. For an edge $ij$, precisely the roots adjacent to $i$ or to $j$ place an endpoint in the first class, and then the edge is certainly cut. With $d$ the ordered density, $d_i$ the weighted degree at $i$ and $V=\sum_i w_i d_i^2$, the expected ordered loss is $d/2-V$. Therefore $b(w)\le d/2-d^2\le1/16$ for every weighting of a triangle- and pentagon-free graph.

The calculation also works in a graph containing pentagons. Write $p$ for the probability that three independently weighted vertices $r,i,j$ have $ij$ an edge and both $i,j$ are reached from $r$ by two-edge walks. Then $b(w)\le d/2-V+p/2$. Any weighting with $b(w)>2/25$ must have $p>7/200$. [Lean proof](../LeafBridge/PentagonTransversal.lean)

## Bias improves the uniform upper bound

Fix a weighting that attains the global maximum $b_G=b$ in a triangle- and pentagon-free graph. Let $\alpha_r$ be the mass outside the two classes. Write $K_r$ for the ordered edge mass between that exterior and the classes. An optimal cut of the exterior has loss at most $\alpha_r^2 b$, by normalization. Adjoin the properly colored root classes and average the two orientations of the exterior cut. This gives $K_r\ge2b(1-\alpha_r^2)\ge2b(2d_r-d_r^2)$ since $\alpha_r\le1-d_r$.

Color each exterior vertex independently with probability $3/5$ of receiving the color opposite the second-neighborhood class. An exterior edge has equal endpoint colors with probability $13/25$. An edge from the exterior to the two classes always reaches the second class, so its probability of equal colors is $2/5$. Averaging over the root gives

$$b\le \frac{13}{25}(d-2V)-\frac{6}{25}b(2d-V).$$

If $b\ge3/50$, then $V\ge d^2$ yields $b\le(307d-641d^2)/625\le94249/1602500<3/50$. This rules out $1/16$ as the best uniform upper bound. The seven-cycle attains $2/49$; this argument leaves the exact supremum for the pentagon-free subclass undetermined. [Lean proof](../LeafBridge/PentagonBias.lean) · [Odd-cycle calculation](CyclePeakMass.md)

## Consequences for a possible counterexample

For any weighting with ordered loss at least $2/25$, deleting edges to hit every pentagon costs **more than $1/50$ of ordered weighted edge mass**. Indeed the remaining graph admits a cut losing less than $3/50$, and reinserting the removed edges costs at most their full mass. The earlier density-dependent estimate also gives $b(w)\le h+(d-h)/2-(d-h)^2$ for an edge transversal of ordered mass $h$. [Density-dependent bound](../LeafBridge/PentagonTransversal.lean) · [Uniform transversal bound](../LeafBridge/PentagonBias.lean)

The seven-cycle provides a positive graph-wide peak in the residual band. Its uniform weights give $b=2/49$ and $d=2/7$. Use two units per vertex to describe the split. Put $(2,2,2,1,0,0,0)$ units on the first shore. The first-shore labels $(0,1,0,1,0,0,0)$ and second-shore labels $(0,0,0,0,1,2,0)$ incur zero defect. Thus the optimized free-shore test has value exactly $2/7$, below $8/25$ by $6/175$. The proof of the odd-cycle maximum uses the least adjacent weight product. [Cycle calculation](CyclePeakMass.md)

The exact weighted quarter covers for twin-free maximal templates through order 17 give a further check. In the residual band $d\le3197/10000$, every covered weighting has $b(w)\le3197/40000=2/25-3/40000$. On a template containing a pentagon that weighting cannot be a true global maximum. This argument uses the weighted quarter bound on the template under consideration, including the product-weight comparison proof for the exceptional order-17 template. [Census and exceptional case](WeightedCoreCensus.md)

For literature context, Wang, Wang, Yang and Yuan prove a stability theorem near $n^2/4$ edges for maximal odd-cycle-free graphs. The weighted argument above applies without a density lower bound. [Paper](https://arxiv.org/abs/2011.11427)
