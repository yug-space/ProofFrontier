# Two adjacent split classes can improve the fractional prism defect

Even after optimizing the four labels independently on each shore, a balanced split with two divided vertices can have strictly smaller defect than every balanced split with at most one divided vertex. Both examples below have ordered edge density in the residual interval. All defect values use unordered edges and the listed unnormalized weights. [Exact verifier](TwoSplitPrism.py)

| Triangle-free template | Weights | Ordered density | Best defect with ≤1 divided vertex | Defect achieved with two |
| --- | --- | --- | --- | --- |
| 11 vertices, graph6 `J@QBKv_T@W?` | 6, 4, 6, 6, 4, 8, 2, 6, 6, 10, 6 | 157/512 | 8 | 7 |
| 14 vertices, graph6 `MQYRKv?KGWeDHWBG?` with edge (2,6) removed | All 1 | 31/98 | 1 | 1/2 |

In the 11-vertex graph the two-split first-shore masses are $(6,4,0,0,3,8,0,0,6,0,5)$. Only vertices 4 and 10 are split. On the uniform 14-vertex graph, assign vertices 0, 2, 8, 9, 11 and 12 wholly to the first shore and place half of each of vertices 1 and 3 on each shore. All remaining vertices are on the second shore. The only defective blocks are the two crossing quarters of edge (1,3). The verifier lists the corresponding labelings and both one-split minimizers.

For each template, fix the full vertices on the first shore. If a single vertex is divided, its first-shore mass is forced by balance. This enumerates all real one-split allocations, with 1,882 possibilities at order 11 and 3,432 at order 14. Fix an allocation and any set of failed edge blocks. Every remaining crossing block forces its endpoint labels to coincide. Contract those equalities and check whether any retained same-shore edge has endpoints in the same component. A conflict rules out every labeling, even with an unlimited number of labels. The verifier checks all sets of failed blocks below the claimed one-split optimum, then verifies the explicit four-label upper bounds.

The uniform bisection obstruction also has a 21-pentagon certificate. Every bisection has four crossing edges on one of these pentagons. Satisfying those four forces equal labels on the endpoints of the remaining internal edge. The Lean proof checks this covering and the explicit two-vertex split. [Lean certificate](../LeafBridge/TwoSplitPrism.lean)

The uniform fractional optimum is exactly $1/2$. To see the remaining numerical bound after nonadjacent rounding, take a balanced allocation with only two divided vertices. Their first-shore masses are $t$ and $1-t$. With all labels fixed, the defect is the linear interpolation of its endpoint values minus $K t(1-t)$. Only the edge between the two vertices contributes to $K$. The coefficient is the sum of its two different-label crossing indicators minus its two equal-label internal indicators, so $K\le2$. Both endpoints are balanced bisections with defect at least 1, giving $q\ge1-2t(1-t)\ge1/2$. The usual nonadjacent rounding step preserves balance and can only decrease the defect until the divided vertices form a clique. Triangle-freeness bounds the clique size by two. [Rounding theorem](../LeafBridge/PrismRounding.lean) · [Quantitative endpoint bound](../LeafBridge/PrismGap.lean)

Run `python3 -B TierA/Erdos23Search/TwoSplitPrism.py` from the project root. The verifier doubles the 14 uniform weights to use integer arithmetic, multiplying all reported defects for that row by four.

## Including the two interior cuts

A second 11-vertex graph, graph6 `JQY]@cYK_s?`, gives a strict separation for $q+D_1+D_2$. Give it weights $(4,10,6,4,4,4,6,8,10,10,6)$. Its ordered density is $193/648$. Each occupied block in each of the 2,008 one-split allocations has weight at least eight. A score below eight would force all prism constraints to hold and both interior graphs to be bipartite. The verifier rules this out for all 2,008 allocations. Four labels attain eight. Giving the first shore masses $(0,10,0,3,4,4,0,0,10,0,5)$ splits adjacent vertices 3 and 10. This admits four labels with $q=7$ and proper interior cuts with $D_1=D_2=0$.

The same graph admits a three-label separation with weights $(8,2,4,4,4,6,6,6,2,8,10)$. Its density $73/225$ exceeds the upper endpoint of the residual band. The optimum with at most one divided vertex is eight. Dividing vertices 4 and 10 gives $q=3$ and interior cuts of total cost four. The lower bound checks all 1,756 one-split allocations and remains valid with arbitrarily many labels.
