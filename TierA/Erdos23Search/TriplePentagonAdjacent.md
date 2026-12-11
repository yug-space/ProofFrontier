# Two adjacent exceptional weights on three marked pentagons

Let a triangle-free graph on 15 vertices have a prescribed partition into three pentagons. Put nonnegative weights $x,y$ on the endpoints of an edge and weight one on each of the 13 other vertices. Some cut missing exactly one edge per pentagon has monochromatic edge weight at most $(13+x+y)^2/25$. The constant is sharp at the balanced blowup of a pentagon with three vertices per class, which has 45 edges and minimum alternating loss nine at unit weights. The bound holds at every density and transfers to any common weight on the other 13 vertices by homogeneity. Together with the nonadjacent calculation, this covers **every choice of the two exceptional vertices**. [Nonadjacent-weight proof](TriplePentagonTransfer.md)

## Forcing the exceptional edge to cross

Cut losses become affine in $x,y$ when the exceptional edge crosses. For an edge within a marked pentagon, 400 of the 500 alternating masks cross it. For a joining edge, 250 cross it. Exact maximization over these masks on all 12,337 marked maximal templates gives the following table. Each entry normalizes deletion cost by $(13+x+y)^2$.

| Exceptional edge | Template-edge combinations | Forced maximum, arbitrary $x,y$ | Forced maximum, $x+y=2$ | Combinations exceeding $1/25$, arbitrary / fixed sum |
|---|---:|---:|---:|---:|
| Within one marked pentagon | 185,055 | $1/25$ | $1/25$ | 0 / 0 |
| Joining two marked pentagons | 261,535 | $7/169$ | $37/900$ | 49 / 1 |

The 446,590 combinations give 59,306 distinct sets of nondominated affine costs. In the only forced-crossing failure with $x+y=2$, template 10,575 has $x=3/4$ at vertex 4 and $y=5/4$ at vertex 10. Its forced minimum is $37/4$ against allowance nine, while its minimum over all alternating cuts is $63/16$. Its ordered density is $587/1800$. There is also a direct fixed-sum argument for every joining edge. With that edge erased the alternating loss is at most eight. Restoring it costs at most $xy\le1$.

## The 49 joining edges

For a cut that may leave the exceptional edge uncut, its weighted cost with common ordinary weight $h$ is
$$a h^2+b h x+c h y+dxy,$$
where $d$ is zero or one. Set $P=(13h,x,y)$ and let $Q(P)$ be $(13h+x+y)^2-25(a h^2+b h x+c h y+dxy)$. It suffices to find a cut with $Q(P)\ge0$ on each part of the unit simplex, since $Q$ is homogeneous.

Each triangle is divided into the four triangles formed by its side midpoints. On a triangle with vertices $P_0,P_1,P_2$, let $B$ be the symmetric bilinear form satisfying $B(P,P)=Q(P)$. A cut certifies the triangle when $B(P_i,P_j)\ge0$ at all six unordered vertex pairs. Indeed, at $P=\sum_i\lambda_iP_i$ with $\lambda_i\ge0$ the value is $\sum_{i,j}\lambda_i\lambda_j B(P_i,P_j)$. The verifier uses integer coordinates and multiplies by a common positive factor. Each of the 49 graphs needs ten certified triangles at maximum depth three. [Integer triangle checker](TriplePentagonAdjacent.py)

A completion to a maximal triangle-free graph preserves the specified pentagons and the exceptional edge. Restricting any certified cut back to a subgraph weakly decreases all monochromatic weights. The enumeration therefore proves the result for every such marked triple, including nonmaximal graphs. The finite enumeration is external to Lean. The preceding proof of the affine two-cut minimax theorem is kernel-checked. [Lean theorem](../LeafBridge/IndependentPairMinimax.lean)

## Middle density interval

For adjacent exceptional vertices at ordered density between 0.2486 and 0.3197, the same calculation proves $D_{\mathrm{alt}}/W^2\le 1/28$ for arbitrary $x,y$, and $D_{\mathrm{alt}}/W^2\le8/225$ at $x+y=2$. The latter is attained on template 1,002 at unit weights and density $68/225$, with vertices 0 and 1 designated as the exceptional edge. With arbitrary choices of the two exceptional vertices, both middle-band upper bounds are sharp; the $1/28$ example uses a nonadjacent pair.

For the $1/28$ target, forced crossing suffices on all but 438 adjacent configurations. Of these, 390 have direct triangle certificates for the stronger quadratic inequality. The remaining 48 occur in four marked templates, each with five alternating cuts missing every edge once. This gives $D_{\mathrm{alt}}/W^2\le3197/100000$ on every subgraph in the band. At fixed sum two, forced crossing leaves 237 configurations. Of those, 45 use the five-cut cover, and each of the other 192 has a single alternating cut certified over the whole segment by its three quadratic coefficients. The replay checks all four five-cut covers edge by edge.

## Replay

From `TierA/Erdos23Search` run:

```sh
clang++ -O3 -std=c++20 -Wall -Wextra -Werror TriplePentagonTransfer.cpp -o /tmp/triple-transfer
uv run --no-project --with pynauty python -B TriplePentagonAdjacent.py /tmp/triple-transfer
```

With the fingerprinted marked-template stream on disk, the Python command also accepts `--classes /path/to/tiles-classes.txt` and runs with standard-library Python. The shared C++ engine uses its separate `--adjacent` mode for these checks. [Cut enumeration](TriplePentagonTransfer.cpp)
