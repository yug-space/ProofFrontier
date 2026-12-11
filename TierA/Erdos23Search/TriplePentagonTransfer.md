# Alternating cuts with two nonadjacent exceptional weights

Let a triangle-free graph on 15 vertices have a specified partition into three pentagons. Give 13 vertices weight one and two nonadjacent vertices weights $x,y\ge0$. Write $W=13+x+y$, $M=\sum_{uv\in E}w_uw_v$, and $D_{\mathrm{alt}}$ for the smallest monochromatic edge weight among cuts missing exactly one edge on each specified pentagon. Density is the ordered quantity $2M/W^2$.

| Weight restriction | Maximum $D_{\mathrm{alt}}/W^2$ | Maximum in the open density interval $(0.2486,0.3197)$ |
|---|---:|---:|
| $x,y\ge0$ | $1/25$ | $1/28$ |
| $x,y\ge0$, $x+y=2$ | $1/25$ | $8/225$ |

All four maxima are attained. By scaling, the first row holds for any common positive weight on the other 13 vertices. If the common weight is zero, every edge has weight zero.

## Why the computation covers every real weight

For nonadjacent exceptional vertices each of the 500 alternating cuts, up to reversal, has an unordered cost $a+bx+cy$ with integer coefficients. Here $a$ counts missed edges between ordinary vertices and $b,c$ count those incident to the two exceptional vertices. Removing coefficient triples dominated in all three coordinates preserves the minimum at all nonnegative weights.

Fix $s=x+y$. Each cost has the form $a+cs+(b-c)x$ on $0\le x\le s$. Its largest value on that interval is $a+\max(b,c)s$. For any two cuts whose coefficients $b-c$ have opposite signs, form the unique convex mixture with zero coefficient of $x$. This gives another affine upper bound $a'+ms$ on the minimum cost. These bounds are sufficient for the maximum over $x$ at fixed $s$. At an interior maximizer on the lower envelope, either one active cut is constant in $x$ or two active cuts have slopes of opposite sign. At an endpoint, some active cut achieves its own maximum there. [Lean two-cut minimax theorem](../LeafBridge/IndependentPairMinimax.lean)

The replay constructs the lower envelope of the resulting affine upper bounds in $s$. On an interval with active line $a+ms$, it maximizes $(a+ms)/(13+s)^2$ by checking the stationary point $s=13-2a/m$ clipped to the interval when $m>0$. For $m=0$ the left endpoint suffices. At fixed $s=2$ it evaluates the active line directly. Slopes, intersections, critical points and normalized values use exact rational arithmetic. The lower bounds in the table come from evaluating all 500 cuts on specific graphs. [Rational verifier](TriplePentagonTransfer.py) · [Coefficient extraction](TriplePentagonTransfer.cpp)

## Coverage and density

The generator starts with the 5,036 order-15 maximal triangle-free graph representatives in the repository census. Exactly 1,933 admit a marked pentagon partition. Their 49,011 partitions give 12,337 isomorphism classes of marked templates. The input stream checked by the verifier has SHA-256 digest `80118673426735cb1fda9ae012012d5e8dc7a60f7ebcf6125b649be3b6c8b974`. [Census generator](TriplePentagonSupports.py)

There are 848,795 pairs already nonadjacent in the marked templates. A completion of a subgraph can add an edge between its exceptional vertices, so the replay also deletes each joining edge in turn and tests its endpoints. These 261,535 extra configurations have maximum $1/28$ for arbitrary $x,y$ and $8/225$ at $x+y=2$. Completing a source graph to a maximal triangle-free graph preserves its three pentagons, because a chord would be part of a triangle. After removing the exceptional edge if necessary, all other added edges have nonnegative cost for each cut. This proves the upper bounds for the original graph.

The resulting 1,110,330 configurations give 72,899 distinct sets of nondominated coefficient triples. In just 61 configurations the unrestricted calculation exceeds one of the two stated middle-band bounds. All 61 belong to representatives 4,155 or 4,157. For each of these two templates an explicit family of five alternating cuts misses each edge exactly once. Therefore $D_{\mathrm{alt}}\le M/5$ also on every subgraph. At ordered density at most $0.3197$ this gives $D_{\mathrm{alt}}/W^2\le3197/100000$, smaller than both middle-band maxima. The masks and the check of every edge are in the rational verifier. This argument uses the density of the source graph and permits its completion to have higher density.

## Witnesses

- For unrestricted density, representative 4,157 attains $1/25$ with all weights one, and also with exceptional weights $0,2$ at vertices $0,5$. Its ordered density is $2/5$.
- For unrestricted $x+y$ inside the band, representative 629 attains $1/28$ with weights $1/2,1/2$ at vertices $3,14$. Multiplying the weights by two gives total weight 28, edge weight 120 and least alternating loss 28, at ordered density $15/49$. Every alternating cut has normalized loss at least $1/28$ here.
- For $x+y=2$ inside the band, representative 1,002 with all weights one has total weight 15, edge weight 34 and least alternating loss 8. Its ordered density is $68/225$.

## Replay

From `TierA/Erdos23Search` run the following commands.

```sh
clang++ -O3 -std=c++20 -Wall -Wextra -Werror TriplePentagonTransfer.cpp -o /tmp/triple-transfer
uv run --no-project --with pynauty python -B TriplePentagonTransfer.py /tmp/triple-transfer
```

If the fingerprinted marked-template stream is already present, pass `--classes /path/to/tiles-classes.txt` to the Python script to use it directly with standard-library Python. The finite enumeration is an external rational certificate. The Lean theorem proves the two-method minimax principle for arbitrary finite cut families.
