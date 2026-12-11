# Vertex-product weights on three tiled pentagons

The rule asking a cut to alternate on each designated pentagon can fail the absolute Erdős target under strictly positive integer vertex weights. The 15-vertex template uses just three pentagons and six joining edges. The failure occurs at ordered edge density about 0.394. The three templates from the preceding fractional-cover experiment all satisfy the alternating absolute bound throughout the middle density band for every vertex weighting. [Preceding examples](TriplePentagonObstruction.md)

## An explicit blow-up

Start with the cycles $(0,1,2,3,4)$, $(5,6,7,8,9)$ and $(10,11,12,13,14)$ in cyclic order. Join vertex 1 to 6 and 11. Join each of 5 and 7 to both 10 and 12. The resulting graph is triangle-free. Replace each vertex by an independent class of the following size, joining two classes completely whenever their template vertices are adjacent.

| Vertices | Class size |
| --- | ---: |
| 1 | 431 |
| 6, 11 | 327 |
| 5, 7, 10, 12 | 196 |
| The other eight | 1 |

The blow-up has $W=1877$ vertices and 693,557 edges. Its best class cut that alternates except for one edge on each designated pentagon deletes **140,926** edges. This exceeds the target, since $25·140926-1877²=21$. The unrestricted optimum is **128,187**, attained by cut mask 5898. With the other classes fixed, the cost is affine in the number of vertices of a class on one side, so a minimum over arbitrary vertex cuts can always be realized with each class monochromatic. The integer verifier tests all 500 alternating class cuts and all 16,384 unrestricted cuts up to complementation. [Verifier](TriplePentagonWeights.py)

## All vertex weights on the three earlier templates in the middle band

Write $m(w)=\sum_{uv\in E}w_u w_v$, $W=\sum_i w_i$ and $D_{\rm alt}(w)$ for the minimum loss of an alternating class cut. Ordered density is $2m(w)/W²$. For each of the earlier 35-, 36- and 39-edge examples, all nonnegative vertex weights satisfy
$$
D_{\rm alt}(w)≤(800/3197)m(w).
$$
In particular $D_{\rm alt}(w)≤W²/25$ whenever $2m(w)/W²≤3197/10000$.

For the 36- and 39-edge graphs, the per-edge alternating cut covers with maxima $1/4$ and $5/21$ immediately prove this bound. On the 35-edge graph, arbitrary edge weights can require the larger fraction $5/19$. The product certificate handles that graph by a tree with 51 nodes and 26 leaves. A branch compares $q w_i$ with $p w_j$. On the branch where $q w_i≤p w_j$, each common neighbor $k$ gives $q w_iw_k≤p w_jw_k$. At each leaf the verifier checks a positive mixture of alternating cut masks and nonnegative prices on these inequalities. Adding the corresponding nonnegative slacks upper-bounds the cut mixture, and each resulting edge coefficient is at most the claimed fraction of the total mixture weight. The proof uses exact integers. [Certificate](TriplePentagonWeights.json) · [Verifier](TriplePentagonWeights.py)

## Every zero-or-one weighting, on every triangle-free triple

A separate exact computation covered all three-pentagon templates when the weights belong to $\{0,1\}$. Every such graph satisfies $25D_{\rm alt}(w)≤W²$ at every density. Scaling allows any common positive value on the support.

The House of Graphs catalogue contains 5,036 nonisomorphic maximal triangle-free graphs on 15 vertices. Its original graph6 checksum matches the graph records embedded in the project census. Exactly 1,933 admit a partition into three pentagons. The 49,011 distinct partitions across the catalogue give 12,337 marked isomorphism types. To preserve the partition during canonicalization, we attach three marked vertices, one to the five vertices of each tile, and distinguish their color from that of the original vertices. [Original order-15 catalogue](https://houseofgraphs.org/data/mtf/MTF_N15.g6) · [Local census provenance](blowups/README.md)

For each type, the computation checks all 32,767 nonempty supports against alternating cuts. Across 404,246,479 type/support combinations the maximum of $D_{\rm alt}/W²$ is $1/25$, attained on one pentagon. The maximum among tested maximal templates whose supported edge density falls strictly between 0.2486 and 0.3197 is $8/225$. Adding edges to any nonmaximal triangle-free triple until it is maximal preserves the three induced pentagons. Deleting the added edges can only decrease the cost of each fixed cut. This transfers the $1/25$ bound back to every subgraph. The density-restricted statistic refers specifically to the tested maximal templates, since the completion can change the density. [Enumeration](TriplePentagonSupports.py) · [Integer cut engine](TriplePentagonSupports.cpp)

## Unequal-weight middle-band search

A separate 24-start local optimization on each of 303 templates (the three fixed examples and 300 seeded random saturated joins) did not find a violating weight vector at densities from 0.249 through 0.3196. The best numerical score located was approximately 0.03616134. Rounding its vertex masses to total 10,000 gave an exact alternating loss of 3,614,816 and unrestricted loss of 2,932,876 at ordered density 0.31960982. The integer verifier includes this rounded benchmark. [Search driver](TriplePentagonWeightSearch.py) The global maximum for arbitrary weights and arbitrary triple joins inside the middle band remains unresolved.

Run from the repository root.

```sh
python -B TierA/Erdos23Search/TriplePentagonWeights.py
clang++ -O3 -std=c++20 -Wall -Wextra -Werror TierA/Erdos23Search/TriplePentagonSupports.cpp -o /tmp/triple-supports
uv run --no-project --with pynauty python -B TierA/Erdos23Search/TriplePentagonSupports.py /tmp/triple-supports
```
