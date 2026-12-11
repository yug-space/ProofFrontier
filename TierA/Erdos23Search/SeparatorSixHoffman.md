# A six-vertex separator that defeats the relative quarter bound

There is a triangle-free graph of diameter two on 3,010 vertices with a six-vertex separator between two shores that each contain an edge. It has 426,022 edges. Every bipartition leaves at least 106,800 edges within its parts, which exceeds one quarter of the edge count by 294½. This gives an exact limit to the relative bound proved for five separator vertices. Erdős #23 allows 362,404 deletions on this graph. One explicit cut loses 140,008 edges. It colors the product layers $(0,0,1)$, the anchors in layer-major order $(1,1,1,1,0,0)$, and the roots $(0,1)$. The Python replay checks its count by exact matrix multiplication. [Lean statements](../LeafBridge/SeparatorSixBlowup.lean)

## Construction

Take the categorical product of the complete graph on three vertices with the 50-vertex Hoffman–Singleton graph. Each of the three layers is independent. Join vertices in different layers when their Hoffman–Singleton labels are adjacent. This gives 1,050 edges. The Hoffman–Singleton construction used in the replay consists of five pentagons, five pentagrams, and edges between them. [Brouwer's graph description](https://aeb.win.tue.nl/drg/graphs/Hoffman-Singleton.html) · [Independent matrix replay](SeparatorSixHoffman.py)

For each layer $c$, add two anchors $q_{c,0}$ and $q_{c,1}$, both adjacent to every vertex of that layer. Join $q_{c,0}$ to $q_{d,1}$ when $c\ne d$. Add adjacent roots $a,b$. Join $a$ to the three anchors indexed by zero and $b$ to the three indexed by one. The resulting graph has 158 vertices and 1,363 edges. The six anchors form a cycle. Deleting them separates the two roots from the product. The Lean checker uses the explicit adjacency rows to verify triangle-freeness, the common-neighbor condition for each pair of distinct nonadjacent vertices, and the product adjacency formula. [Lean graph certificate](../LeafBridge/SeparatorSixData.lean)

Replace each product vertex by 20 independent twins and each root by two independent twins. Keep one copy of each anchor. Each pair of adjacent original vertices induces all edges between its two classes. The five contributions to the edge count are 420,000 within the product, 6,000 between product and anchors, six among anchors, twelve between roots and anchors, and four between the root classes. Triangle-freeness and diameter two persist. The proof verifies that precisely six expanded vertices form the separator. [Lean expansion](../LeafBridge/SeparatorSixBlowup.lean)

The single-edge shore in the general reduction can also be enforced. Keep one copy of each root and place the two spare twins on product vertex zero. This preserves the order and the lower bound of 106,800 deletions. There are now 426,577 edges, so the lower bound exceeds a quarter by 155¾. The six anchors separate exactly two adjacent root vertices from the product, and the explicit cut above loses 140,285 edges. [Lean counts and cut bound](../LeafBridge/SeparatorSixBlowup.lean) · [Finite reduction](../LeafBridge/SeparatorLift.lean)

## Lower bound for every cut

Let $A$ be the adjacency matrix of the 50-vertex base. Lean verifies $A^2=6I-A+J$ and that all row sums are seven. Cauchy–Schwarz applied to $(A+3I)x$ and $(A-2I)x$ yields

$$
-3\lVert x\rVert^2 \le x^T A x
\le 2\lVert x\rVert^2 + \frac{(\sum_i x_i)^2}{10}.
$$

Represent a cut of the product by its three sign vectors $x,y,z$. Put $E=x^TAy+x^TAz+y^TAz$. Apply the lower quadratic bound to $x+y+z$ and the upper bounds to the three pairwise differences. The identity
$\lVert x+y+z\rVert^2+\sum_{u<v}\lVert u-v\rVert^2=450$
and Cauchy–Schwarz on each difference give

$$
6E \ge -2700-\frac1{50}\sum_{u<v}\left(\sum_i (u_i-v_i)\right)^2,
$$

where $u,v$ range over the three sign vectors. Each layer total lies in $[-50,50]$. For three real numbers in that interval their three squared differences sum to at most 20,000, as follows by ordering them and bounding the gap between the extremes. Hence $3E\ge-1550$. The number of product edges that remain monochromatic is the integer $(1050+E)/2$, at least $\lceil 800/3\rceil=267$. [Lean sign-energy proof](../LeafBridge/SeparatorSixSpectral.lean)

The integral twin-rounding theorem takes any cut of the expansion to a cut constant on each twin class with weakly smaller loss. Each monochromatic product edge of the rounded cut then contributes $20^2$ actual edges. This proves the required lower bound of $267\cdot 400=106{,}800$ on all cuts. [Integral rounding lemma](../LeafBridge/IntegralBlowup.lean) · [Graph-level inequality](../LeafBridge/SeparatorSixBlowup.lean)

## Replay

From the repository root, run the matrix and construction checks with the following command.

```sh
uv run --no-project --with numpy python TierA/Erdos23Search/SeparatorSixHoffman.py
```

The three Lean modules check the lower bound for every cut without enumerating the $2^{150}$ sign assignments. Their axiom audits use only standard Lean axioms.
