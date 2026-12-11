# The per-edge cut cover fails on three census graphs

The universal edge-loss probability $800/3197$ would give Erdős's bound throughout the middle density band. Three maximal triangle-free graphs in the House of Graphs catalogue have a strictly larger optimum over all distributions on cuts. Their vertex-product weights still satisfy the conjectured bound throughout that band.

| Vertices | Catalogue line (one-based) | Edges | Exact minimax edge-loss probability | Unweighted minimum loss |
| ---: | ---: | ---: | ---: | ---: |
| 17 | 81,087 | 39 | 35/139 | 8 |
| 18 | 613,321 | 42 | 21/83 | 10 |
| 18 | 617,236 | 47 | 326/1297 | 10 |

The sample first retained graphs with distinct open neighborhoods. It ranked them by four-cycle count divided by squared edge count, or by degree range with more regular graphs first. The table gives witnesses rather than an exhaustive classification at either order. The archive contains 164,796 maximal triangle-free graphs at order 17 and 1,337,848 at order 18. [House of Graphs census](https://houseofgraphs.org/MTF)

## Sharp upper and lower certificates

For each graph the certificate supplies a multiset of cuts and a nonnegative integer weight on each edge. The largest expected monochromatic fraction over its edges equals the ratio in the table. Conversely, every cut loses at least that fraction of the total adversarial edge weight. The checker evaluates all cuts up to complementation using Gray order and verifies both inequalities with integers.

The edge weights in the three dual certificates cannot equal products of vertex weights. On the four-cycle $0,5,4,9$, the opposite edge products must agree for vertex-product weights. In catalogue order as listed in the table, the products are $6,8$; $3,2$; and $1400,2847$.

## Order-18 product certificates

For each of the two 18-vertex templates, the second checker proves the following claim for every nonnegative vector $w$. Some cut loses at most $800/3197$ of the total edge mass $M=\sum_{ij\in E}w_iw_j$. The choice of cut distribution depends on $w$.

A node splits on $q w_i\le p w_j$ or $p w_j\le q w_i$ with positive integers $p,q$. In the first branch, each common neighbor $k$ yields the valid inequality $q w_iw_k-p w_jw_k\le0$. Reversing the comparison gives the rows for the second branch. This split is exhaustive even when some weights vanish.

The trees have 9 nodes and 5 leaves for line 617,236, and 6,771 nodes and 3,386 leaves for line 613,321. At a leaf put $x_{ij}=w_iw_j$, and let $R x\le0$ collect the branch's common-neighbor inequalities. Let $a_e$ count the weighted number of certificate cuts leaving $e$ monochromatic and let $L$ be the total cut multiplicity. A nonnegative integer vector $y$ satisfies

$$
3197\max_e(a_e-(y^TR)_e)\le800L.
$$

Since $y^TRx\le0$, the mean loss $a^Tx/L$ is at most $(800/3197)M$. For total vertex mass normalized to one and ordered density $2M\le3197/10000$, this is at most $1/25$. The published high-density theorem gives the complementary range for ordinary triangle-free blowups. [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179)

## Independent absolute certificate for line 613,321

A second certificate proves the absolute target directly under the upper density bound. Normalize the weights to sum one and put $X_{ij}=w_iw_j$ for $i\le j$. The diagonal entries have coefficient one, and the off-diagonal entries coefficient two, in the normalization $\sum_i X_{ii}+2\sum_{i<j} X_{ij}=1$. The ordered density satisfies $2\sum_{ij\in E}X_{ij}\le3197/10000$.

The certificate considers every possible largest-weight vertex and then branches on weight comparisons. Besides the density row it uses three kinds of rows bounded above by zero. These are $-(w_i-w_j)^2$, the negative of a known nonnegative comparison difference times any vertex weight, and the negative of a product of two known nonnegative comparison differences. Each expands into integer coefficients on $X$.

Across the 18 largest-vertex cases there are 4,883 leaves. At every leaf the certificate supplies cuts with total multiplicity $M$, nonnegative row prices, and a price $d$ on the density bound. It subtracts the priced rows from the total cut-load vector. If $b$ is the largest remaining coefficient divided by its normalization coefficient, the expected loss is at most $(b+3197d/10000)/M$. The verifier checks that this is at most $1/25$ using integers, and recomputes every row and cut from the graph. This proof is independent of the relative cut-mixture estimates above.

All three checkers run with Python's standard library and assertions enabled.

```sh
python3 -B TierA/Erdos23Search/counter_mtf_barrier.py
python3 -B TierA/Erdos23Search/counter_mtf_products.py
python3 -B TierA/Erdos23Search/counter_mtf_absolute.py
```

To check provenance as well, pass the original catalogue files as `--order17 MTF_N17.g6 --order18 MTF_N18.g6.gz` to the first command. The verifier checks the decompressed SHA-256, line count, and exact graph6 record at the stated line. [Order 17](https://houseofgraphs.org/data/mtf/MTF_N17.g6) · [Order 18](https://houseofgraphs.org/data/mtf/MTF_N18.g6.gz)
