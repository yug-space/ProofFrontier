# Two shared terminals can invalidate the branch average

Keep the weights of two terminals $u,v$ fixed. Write $M$ for the total weight outside them. For each component of the graph after removing the terminals, let $m_i$ be its private weight and $p_i=m_i/M$. Inflate that component's private weights by $1/p_i$, with the two terminal weights unchanged. For terminal parity $s$ let $h_i(s)$ be the minimum cost on this inflated branch, and put
$$
B=\min_s\sum_i p_i h_i(s).
$$
Optima of the branches can prescribe opposite parities. Even $B$ can exceed the conjectured absolute target inside the unresolved density band.

## The smallest obstruction

Take a five-cycle whose nonadjacent terminals split it into a path of length two and a path of length three. The optimal bipartition on the first branch forces equal terminal colors; the second forces different colors. Both individual optima are zero. Every triangle-free graph on fewer than five vertices is bipartite, so a bipartition of the whole graph simultaneously optimizes all the branches.

Give the two terminals weight 3 each and the three private vertices weight 2 each. The branch shares are $1/3$ and $2/3$. In parity order (same, opposite), the inflated conditional minima are $(0,18)$ and $(9,0)$. Both shared-parity averages are 6. The target is $12²/25=144/25$, and the unrestricted optimum is 4. This example has exactly two components and ordered density $7/18$. The same five-cycle, with one terminal weighted 8 and all other vertices weighted 1, still has incompatible branch optima at ordered density $19/72$, within the middle band.

Lean verifies the five-cycle edge list, both paths’ conditional minima, the original cycle’s minima, and the perfect cut on every smaller triangle-free graph. [Lean proof](../LeafBridge/TwoTerminalBarrier.lean)

## A quantitative obstruction inside the middle band

Give $u$ and $v$ weight 75 each, with no edge between them. Form four disjoint private five-cycles. On each label the classes $0,1,2,3,4$ in cyclic order and use weights $(2,18,2,20,20)$. Join $u$ to classes 1 and 4, and $v$ to classes 1 and 3. Add a fifth private component consisting of a vertex of weight 8 adjacent to both terminals. This gives a triangle-free template on 23 vertices, and all edge weights are the products of the endpoint weights. The separator consists of two vertices of this weighted template. In the simple blow-up it corresponds to two classes of 75 vertices each.

The total weight is $W=406$ and the unordered edge weight is 26,208. The ordered density is $1872/5887≈0.317989$, between 0.2486 and 0.3197. Each pentagon branch has private mass 62, the last branch has mass 8, and their total private mass is 256.

| Private component | Number | Share per component | Inflated cost, same | Inflated cost, opposite | Actual cost, same | Actual cost, opposite |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Pentagon | 4 | 31/128 | 6541824/961 | 5946624/961 | 400 | 1386 |
| Common neighbor | 1 | 1/32 | 0 | 19200 | 0 | 600 |

The weighted averages of the two inflated columns are both **204432/31**. Hence the branch estimate exceeds $W²/25=164836/25$ by **884/775**. The actual global conditional minima are **1600** and **6144**, so the unrestricted cut easily meets the conjectured bound. The four equally weighted copies preserve the total inflated contribution, while their private-private edges contribute proportionally less to the actual density. The verifier checks every internal coloring per branch. Its exhaustive mode also checks all $2^{22}$ cuts of the template up to complementation. As usual, independently rounding each class of clones to its better color does not increase the cost, so the unrestricted template optimum is exact for the simple integer blow-up. [Exact verifier](TwoTerminalSearch.py)

## What bipartite branches can establish

Suppose the terminals are nonadjacent and each branch including the terminals is bipartite. Fix any proper coloring on each branch. If its parity disagrees with a requested parity, flipping the color of one terminal suffices. The aggregate price after multiplying by $p_i$ is at most the original weight of edges from that terminal into its branch, since the inflation cancels on terminal-private edges. This works with either choice of terminal.

Divide the branches according to their chosen proper parities. For either group, its terminal-edge mass is at least twice its aggregate cost under the wrong parity. The total edge mass is consequently at least $4B$. In particular $B≤W²/25$ whenever the ordered density is at most $8/25$. If the terminals are adjacent and all augmented branches are bipartite, the opposite parity has zero cost in every branch.

These observations exclude quantitative middle-band obstructions on at most six template vertices. If a branch is nonbipartite it has at least five vertices including the two terminals. With a second private component and at most six total vertices, this branch is exactly a five-cycle and the other component is a singleton. Its terminals must be adjacent, since removing two nonadjacent vertices disconnects a five-cycle. The singleton attaches to at most one terminal. Equal terminal colors on the cycle can lose exactly the terminal edge. If that edge exceeds the absolute target, the weighted five-cycle bound gives an opposite-parity cut within the target; the singleton contributes zero under that parity. The 23-vertex construction does not establish minimality within the middle band, and it uses five components after removing the terminals.

```sh
python -B TierA/Erdos23Search/TwoTerminalSearch.py --exhaustive
```
