# A barrier for cuts supported on two adjacent neighbourhoods

There is a maximal triangle-free graph on 4,200 vertices with 2,495,136 edges in the open middle-density band. For every adjacent pair of vertices $u,v$, any cut with one side contained in $N(u)\cup N(v)$ loses at least 705,672 edges. The target is 705,600. Another cut loses only 12,474 edges. This obstruction applies even when different twins from the same class can be placed on opposite sides.

## Construction

The heavy core has seven classes on either side, indexed by the nonzero binary vectors in three dimensions. Join $a$ on the first side to $b$ on the second exactly when $a\cdot b=1$. Give each heavy class 297 independent twins. For each of the 21 missing cross pairs $(a,b)$ add two light vertices $x^0_{ab}$ and $x^1_{ab}$. Each is joined to both heavy classes $a,b$. Join opposite light types exactly when their index pairs share no endpoint.

There are 28 edges between heavy classes, 84 incidences between a heavy class and a light vertex, and 336 edges among light vertices. Triangle-freeness follows from the missing-pair rule and the disjointness of the indices of any adjacent light vertices. In the 56-class graph every nonedge has a common neighbour. The finite verifier checks each pair. All classes have positive degree, so distinct twins also have a common neighbour. This proves maximality. Colouring the heavy and light bipartite blocks by their respective bipartitions costs one set of 297 edges per light vertex. The disjoint-block reduction therefore already certifies this graph.

## Why every neighbourhood-supported cut fails

The union of the neighbours of two adjacent heavy vertices contains four heavy classes on each side. For a heavy–light edge it meets one class on one side and five on the other. For a light–light edge it meets two classes on either side. In particular it never meets more than five classes per side.

For the unweighted 14-vertex core, any cut with true on at most five classes of either side loses at least eight edges. One short finite check fixes the selected subset on the left. When it has two to five elements, choosing the colour of each right vertex independently still loses at least eight. The graph is symmetric between left and right. With at most one selected vertex per side, at most eight of its 28 edges are cut. As a separate check, direct enumeration of the $2^{14}$ masks finds precisely 86 cuts losing fewer than eight edges. Each such mask selects at least six vertices on one side.

For a cut that splits twins, choose one representative independently and uniformly in each heavy class. Each admissible choice loses at least eight edges of the unweighted core. The expected number lost equals the original heavy loss divided by $297^2$. Thus the heavy loss alone is at least $8\cdot297^2=705672$. Across the three kinds of root edge, direct enumeration of all eligible supports gives minimum core losses of 10, 8 and 14 respectively.

For a cyclically ordered pentagon $L,A,B,R,C$, fix the Clebsch character whose unique monochromatic cycle edge is $AB$. Up to complement, a vertex with a fixed character value is true exactly if it is adjacent to $A$ or $B$. The two flexible double-profile classes are $N(B)\cap N(L)$ and $N(A)\cap N(R)$. All their members also lie in the neighbourhood union. Hence the obstruction covers every individual exact-profile character, even when twin labels are chosen individually. The relaxed profile rule permits additional root adjacencies in the image and has a different set of cuts.

## Reproduction

From the maths root run `python3 -B TierA/Erdos23Search/defender_barrier.py` for the finite graph check. From `TierA/LeafBridge`, run `lake env lean DefenderBarrier.lean` for the Lean proofs.

The min-cut procedure for individual exact-profile characters is in `defender_rooted_cut.py`. Its two free classes have distinct, adjacent pentagon types and are each independent. Complementing the bit on one free class makes every free–free penalty a disagreement cost. Edges to fixed vertices contribute unary costs. The resulting integral minimum cut gives the optimal character, and its returned partition is checked against the original edge list. On the 225 maximal dihedral representatives from moduli 7 through 18 in the middle band this search found an individual cut meeting the target in every representative. Generate the input with `challenger_dihedral 7 18 --list-maximal`.
