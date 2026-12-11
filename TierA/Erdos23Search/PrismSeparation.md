# A smallest graph separating two prism cut arguments

There is an 11-vertex maximal triangle-free graph with a balanced recursive triangular-prism split tree and no acyclic cyclic orientation of a proper three-coloring. Its graph6 string is ``J?`F?|wlF_?``. It has 21 edges and distinct open neighborhoods.

The first shore is $\{0,1,4,5,8,9\}$ and induces the six-cycle $0,4,8,1,5,9,0$. Its complement induces the five-cycle $2,6,7,3,10,2$. The top-level labels in vertex order are $(0,0,2,2,1,1,0,1,2,2,0)$. Every crossing edge has equal labels, and every same-shore edge has different labels. Split the six-cycle into its two independent triples. Split the five-cycle at $\{3,7\}$ versus $\{2,6,10\}$ using labels $2,1,0,0,1$ at $2,3,6,7,10$ respectively. The remaining edge and three-vertex path each split into balanced independent shores. The entire tree uses five splits and has six edgeless leaves.

Every one of the 36 proper labeled three-colorings satisfies $c(0)=c(1)$, $c(4)=c(5)$, and $c(8)=c(9)$. The three colors on that six-cycle repeat cyclically, so its orientation always contains a directed cycle in one direction or the other.

**Eleven is minimal.** Given a balanced first prism split, shift the labels on one shore by one modulo three to get a proper coloring whose crossing edges all point from the first shore to the second. Any directed cycle must remain within one shore, and its length is divisible by three. A triangle-free graph has no directed three-cycle, so a directed cycle uses at least six vertices. Up to order ten, both balanced shores have at most five vertices. The shifted coloring is then acyclic. A graph consisting of an edgeless leaf already admits a proper acyclic coloring.

Run `python3 -B TierA/Erdos23Search/PrismSeparation.py` from the project root. The independent verifier decodes the graph6 record, checks triangle-freeness and maximality, verifies every tree node, and inspects all $3^{11}=177147$ labeled colorings. It finds 36 proper colorings, all with six vertices on directed cycles. [Verifier](PrismSeparation.py)

Lean proves the balanced tree in the same `PrismCuts.Tree` type as the recursive cut theorem, triangle-freeness, and exclusion of every global forward order. The order-ten minimality argument is given above. [Lean witness](../LeafBridge/PrismSeparation.lean)
