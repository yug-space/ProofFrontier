# Exact free-shore prism optimization

The optimizer accepts integer vertex weights and searches all four-label maps on both shores, over real allocations. It returns a rational minimum, both label maps and the first-shore masses. It uses Python's standard library and the existing graph6 reader. [Optimizer](FreePrismOptimizer.py) · [Lean reduction to one split](../LeafBridge/PrismFreeMass.lean)

```sh
python3 -B TierA/Erdos23Search/FreePrismOptimizer.py --example fourteen
python3 -B TierA/Erdos23Search/FreePrismOptimizer.py --example seven
python3 -B TierA/Erdos23Search/FreePrismOptimizer.py --example mycielski
python3 -B TierA/Erdos23Search/FreePrismOptimizer.py --graph6 'J@QBKv_T@W?' --weights 6,4,6,6,4,8,2,6,6,10,6
python3 -B TierA/Erdos23Search/FreePrismOptimizer.py --self-test
```

For total weight $W$, unordered edge mass $m$, unordered prism defect $q$ and first-shore mass $s$, the normalized score is $(2m+4q+(8/25)(s-W/2)^2)/W^2$.

| Template | Exact optimum | Density | Unordered defect at optimum | First-shore fraction | Margin below $8/25$ |
| --- | --- | --- | --- | --- | --- |
| Uniform 14-vertex witness | $779/2450$ | $31/98$ | 0 | $3/7$ | $1/490$ |
| Weighted 11-vertex witness | $3929/12800$ | $157/512$ | 0 | $15/32$ | $167/12800$ |
| Weighted 23-vertex Mycielski template | $11018/34225$ | $436/1369$ | 1 | $17/37$ | $-66/34225$ |
| Uniform seven-cycle | $2/7$ | $2/7$ | 0 | $1/2$ | $6/175$ |

## Search and lower bounds

The one-split theorem guarantees an optimum with all but one vertex wholly on one shore. On any such line with fixed labels and variable first-shore mass $t$ of the split vertex, $q(t)=a+kt$ for an integer $k$. Differentiating the score gives $4s-2W=-25k$ at every interior optimum. The program enumerates whole allocations and these possible interior points on one representative of each pair of complementary shores. It minimizes the integer $50(4q)+(4s-2W)^2$. It uses greedy label assignments only to supply incumbent upper bounds.

For each candidate, crossing blocks request equal endpoint labels and internal blocks request unequal labels. The optimizer contracts retained equalities and tests four-colorability of the resulting inequalities. A contradictory inequality and the equality path joining its endpoints give a set in which at least one block must fail. The search branches on which block fails. If the contracted graph requires five colors, it branches over all retained blocks. This step covers label changes on either fragment of a split vertex. The search is exponential in the number of positive-weight vertices.

The 14-vertex lower bound also has a short certificate. A six-vertex shore has zero defect. Beating that score would require $|s-7|<1$ and $q<2/25$. At a one-split quarter-grid optimum, every positive defective block has mass at least $1/4$. Thus any improvement would have zero defect. If the split is fractional, select the shore of its split vertex that produces a seven-vertex bisection. Every retained block previously had positive mass, so this bisection still has zero defect. This contradicts the pentagon certificate covering all 3,432 bisections. The same contradiction holds for integral $s=7$. [Lean bisection and six-vertex certificates](../LeafBridge/TwoSplitPrism.lean)

The self-test checks all 64 sign patterns on four nodes, a five-clique palette obstruction, three weighted fixtures, the seven-cycle, and the 14-vertex pentagon certificate. It independently enumerates the full quarter grid and the occupied-fragment label assignments on two four-vertex fixtures and one five-vertex fixture.

## A certified positive-defect optimum

The minimum weighted four-coloring loss of the underlying graph is a lower bound on $q$ at every allocation. Independently choose an occupied fragment of each vertex with probabilities proportional to its masses. Keep first-shore labels and apply the same fixed-point-free permutation to all second-shore labels. Every edge that acquires equal endpoint colors came from a failed prism block. Taking expectations proves the bound, which is attained when all weight lies on one shore.

For the twice-Mycielski pentagon with weights eight at vertices 0 and 6 and one elsewhere, this lower bound is exactly one. At atomic allocations of defect one, exactly one of the 58 unit-weight edges fails. This edge must be internal and have equal labels: if its endpoints lie on opposite shores and have different labels, choose a fixed-point-free permutation that avoids matching this particular pair, producing a proper four-coloring of the original graph. Thus the two endpoints have the same shore and label. Contracting them reduces feasibility to finding a homomorphism into the eight possible shore–label states. Domain propagation and exhaustive branching certify that no atomic allocation of defect one has shore mass 12, 13, 14 or 18, or their complements. There is such an allocation at mass 17. [Independent contraction solver](PrismOneDefect.py)

The mass-17 witness has variable numerator $200+36=236$. At a quarter-grid optimum, increasing the defect by even a quarter raises that numerator to at least 250. Any improvement must therefore retain defect one. On a one-split line the defect is affine, with both integral endpoints at least one. If an interior point attains one, both endpoints attain one. A segment that beats the closest feasible atomic mass must straddle $37/2$. If its split vertex has unit weight, its endpoints have masses 18 and 19. If the vertex weighs eight, at least one endpoint or its complement has mass 12, 13, 14 or 18. All these possibilities were excluded. The positive-defect optimum exceeds $8/25$ by $66/34225$. The underlying weighting has binary loss $34/1369$ and is not a graph-wide maximum. [Graph construction and binary cut replay](FractionalPrismBarrier.py)
