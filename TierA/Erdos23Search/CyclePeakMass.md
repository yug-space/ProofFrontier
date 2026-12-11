# Independent mass at a weighted odd-cycle maximum

Write $b$ for the minimum **ordered** monochromatic edge weight, with total vertex weight one. For every odd $k\ge5$ there is a positive global peak with $b=2/k^2$ and largest independent weight $(k-1)/(2k)$. Thus no positive constant gap from $1/2$ works for all positive peaks. A universal proposed bound $\alpha_w\le 1/2-cb$ would require $c\le5/4$ by the five-cycle. These examples leave open the existence of such a bound for general graphs and $0<c\le5/4$.

## The entire equality class for odd-cycle targets

Suppose $G$ has a homomorphism to the odd cycle $C_k$ and contains a $C_k$. Write $z_i$ for the sum of weights in fiber $i$. For each $i$, a cut of the target puts just the edge $i(i+1)$ on one side. Pulling the cut back gives $b\le2z_i z_{i+1}$. Some adjacent pair has sum at most $2/k$, so $b\le2/k^2$. Put weight $1/k$ on the vertices of a contained cycle and zero elsewhere. Every cut loses some cycle edge, attaining the upper bound.

If a weighting attains that bound, each adjacent product is at least $1/k^2$. Every adjacent sum is then at least $2/k$. Their sum is two, so every adjacent sum equals $2/k$ and the product bound forces both weights to equal $1/k$. The actual edge mass between each pair of adjacent fibers must now equal $1/k^2$, so every two positive vertices in consecutive fibers are adjacent. Consequently the positive support is a complete blowup of $C_k$, with largest independent weight $(k-1)/(2k)$. If the peak additionally maximizes the sum of squared weights among all maximizers, all positive mass in each fiber sits on a single vertex. Concentrating the mass this way preserves the minimum and strictly increases its square sum whenever a fiber has two positive vertices.

This covers every nonbipartite triangle-free cactus. Take $k$ to be its shortest odd cycle length. Each bridge and even cycle maps to an edge of $C_k$. Map each odd cycle once around $C_k$ and use backtracking steps in pairs for its extra length. Rotate the maps to agree where the blocks meet.

## Sharp five-cycle tradeoff

Write the weights in cyclic order as $(u,x,v,y,z)$ and prescribe the mass $s=u+v\ge2/5$ of the independent pair. The maximum achievable ordered cut minimum is

$$
b_{\max}(s)=\frac{(\sqrt{s(2-s)}-s)^2}{2}.
$$

Indeed the unordered minimum is the minimum cyclic edge product, since at least one cycle edge must be monochromatic and each edge can be chosen as the only such edge. Write that product as $r^2$. Then $sx=(u+v)x\ge2r^2$ and $y+z\ge2r$. Summing with $x+y+z=1-s$ gives $2r^2+2sr\le s(1-s)$. The positive root is $r=(\sqrt{s(2-s)}-s)/2$. Set $u=v=s/2$, $y=z=r$, and $x=2r^2/s$ to attain equality. At $s=1/2$ the precise maximum ordered loss is $(2-\sqrt{3})/4$, approximately $0.0669873$.

## Near the five-cycle maximum

Let $G$ map to $C_5$, allowing arbitrary missing edges between its fibers, and suppose $b\ge399/5000=0.0798$. Then **every independent set has weight strictly less than $17/40=0.425$**. Write $a_i$ for the independent-set mass within fiber $i$. The single-monochromatic-edge cuts give $z_i z_{i+1}-a_i a_{i+1}\ge399/10000$. Hence each adjacent sum exceeds $1997/5000$. The other four fiber masses can be paired as two adjacent pairs, so each $z_i\le503/2500$. Substitution gives $a_i a_{i+1}\le3/5000$.

If the independent mass were at least $17/40$, some $a_i\ge2/25$. Its two neighbors would each have mass at most $3/400$. Of the remaining adjacent pair, one must have mass at least $1/10$, since otherwise even with $a_i=503/2500$ the total would be too small. The other then has mass at most $3/500$. Adding the bounds gives $2(503/2500)+2(3/400)+3/500=0.4234$, a contradiction.

The Lean file proves the exact minimum for the actual five-cycle graph, uniqueness of its maximizing weights, the sharp tradeoff arithmetic, the general cyclic equality lemma, and the near-critical fiber inequality. The homomorphism and cactus arguments above are mathematical deductions. [Lean proofs](../LeafBridge/CyclePeakMass.lean)
