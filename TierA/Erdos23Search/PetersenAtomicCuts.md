# The five-cut bound on a weighted Petersen graph

An exact-half split of indivisible weighted vertices can fail the five-cut test even when labels are unrestricted and both shores admit proper cuts. The same example passes once one twin class may be split. It answers the atomic weighted version of the recursion.

Number the vertices of the Petersen graph by the two-element subsets of $\{0,1,2,3,4\}$ in lexicographic order. Two subsets are adjacent when they are disjoint. Give the ten vertices weights $(5,5,5,6,6,5,1,5,6,6)$. Total weight is 50, unordered edge mass is $m=377$, and ordered density is $377/1250=0.3016$. The minimum actual monochromatic edge weight is 65, below the conjectured target 100.

The only half-weight shores are $S=\{0,1,2,5,7\}$ and its complement. Indeed $S$ contains five vertices of weight five. The complement has four sixes and one unit. Express a proposed shore mass as five times its cardinality plus an adjustment from $-4$ to $4$. A mass of 25 requires exactly five vertices and zero adjustment. This holds for $S$ and its complement only. Both induced graphs are bipartite.

For this split, any prism labeling has weighted defect at least 65. To check all possible label sets, enumerate subsets of the 11 crossing edges. Contract the edges of a chosen subset, then assign one distinct label per resulting component. For any original labeling, choose its complete set of equal-label crossing edges. The component labeling then preserves the status of every crossing edge and can only remove same-shore defects. The minimum over these 2,048 choices is 65. Three labels attain it, with color classes $\{0,1,9\}$, $\{2,3,5,6,7,8\}$, and $\{4\}$. Thus the best five-cut numerator is $377+2(65)=507$, which exceeds $50^2/5=500$.

In the ordinary 50-vertex blowup, put $(5,5,5,0,6,0,0,0,0,4)$ twins of each class on the first shore. Each shore now has 25 vertices, and only class 9 is split. Use labels $(0,1,0,2,2,1,1,0,0,0)$ on both shores. The defect drops to 47. The two interior graphs have proper cuts with class masks 19 and 160. The resulting numerator is $377+2(47)=471$, below 500.

Run `python3 -B TierA/Erdos23Search/PetersenAtomicCuts.py` from the project root to reproduce the complete atomic minimization and verify the successful split. [Exact verifier](PetersenAtomicCuts.py)

Lean also checks the unrestricted-label lower bound, its sharp three-label witness and the one-class split. [Lean proof](../LeafBridge/PetersenAtomicCuts.lean)
