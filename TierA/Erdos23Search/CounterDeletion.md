# Independent deletion and reinsertion in Erdős problem 23

The proposed increment fails even for the uniform five-cycle. Its cut optimum is one. Removing any nonempty independent set of size one or two leaves a bipartite graph, so an optimal exterior cut costs zero and every completion costs at least one. The allowed increments are $9/25$ and $16/25$ edges.

## An obstruction inside the middle density interval

Take the graph on the integers modulo 13 with differences $\pm4,\pm6$. It is maximal triangle-free with 26 edges, density $2e/n^2=4/13$, and minimum monochromatic loss six. For every nonempty independent deletion, minimize the pair (exterior loss, added loss) lexicographically over exterior cuts and their completions. This allows every favorable choice among tied exterior optima.

| Deleted vertices $k$ | Exterior optimum | Best added loss | Allowed increment $k(26-k)/25$ | Number of sets |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 2 | 1 | 13 |
| 2 | 3 | 3 | 48/25 | 52 |
| 3 | 2 | 4 | 69/25 | 78 |
| 4 | 1 | 5 | 88/25 | 26 |
| 4 | 2 | 4 | 88/25 | 13 |

All 182 independent deletions fail. The full graph still satisfies the conjectured bound $6\le169/25$. In fact every row has an exterior optimum that extends to a globally optimal cut.

The failure persists for arbitrary positive vertex weights with minimum $l$ and maximum $h$ whenever $23h^2<25l^2$. Every completion costs at least $6l^2$. The optimum on the retained graph costs at most $q_k h^2$, using the cuts in the table with $q_k=4,3,2,2$ for the four deletion sizes. If $W$ is total weight and $p$ the weight deleted, then $p(2W-p)=p^2+2p(W-p)\le k(26-k)h^2$. Since $25q_k+k(26-k)\le138$ and $138h^2<150l^2$, the increment fails for every independent set. Taking all weights in $[100,101]$ keeps the density between $(4/13)(100/101)^2$ and $(4/13)(101/100)^2$, strictly inside the middle interval.

## What happens if the full budget is available

Consider any vertex $v$ of the 13-vertex graph. Its four neighbors form a maximal independent set. Assign any nonnegative weights of total $Y$ to these neighbors and a common weight $t\ge0$ to the other nine vertices. Delete exactly $N(v)$. There exists a cut optimal on the retained graph whose completion meets the **full** target $(9t+Y)^2/25$.

By translation, take $v=4$. A cut encoded by bit mask 63 loses six edges in the full unweighted graph and two edges outside $N(4)$, where two is the exterior optimum. In the cyclic labeling, the four maps fixing 4 that multiply displacements by 1, 5, 8 or 12 are automorphisms and act transitively on its neighbors. All four image cuts are still optimal on the exterior. Each has four monochromatic border edges. Averaging them gives expected monochromatic border degree one at every exceptional vertex. The average full loss is therefore $2t^2+tY$. The identity

$$
4\big[(9t+Y)^2-25(2t^2+tY)\big]=(2Y-7t)^2+75t^2
$$

proves the full target. Every exterior cut costs zero when $t=0$ and the same cuts work. The unrestricted slack-aware induction remains unresolved.

## Exact recovery on triangle-free cactus graphs

On every connected triangle-free cactus with at least one edge and arbitrary nonnegative vertex weights, **some open neighborhood** and **some maximal independent set** each admit an optimal exterior cut extending to a globally optimal cut. The two sets can differ. Here a cactus is a graph whose blocks are bridges and cycles.

For each odd cycle mark a minimum-cost edge, where edge cost is the product of its endpoint weights. A cut must lose at least the sum of these costs since distinct cycles are edge-disjoint. This bound is attained. Color each odd cycle so just its marked edge is monochromatic, and color every bridge and even cycle properly. Attach blocks in the block tree, swapping their colors as necessary to agree at each shared articulation. This specifies a global minimum cut.

For the maximal independent deletion, process odd cycles in block-tree order and select an endpoint of each marked edge. When adding a cycle, only its attachment articulation can give a conflict with vertices selected in earlier blocks. If the articulation is unselected, choose an endpoint distinct from it. If it is selected and lies on the marked edge, that edge is already covered. If it is selected and lies off the marked edge, at least one endpoint is not adjacent to it, since the graph is triangle-free. The resulting independent set covers every marked edge. Extend it to a maximal independent set. The restriction of the global minimum cut is proper on its complement and therefore optimal there.

For neighborhood deletion in a graph with more than one odd cycle, take a leaf odd-cycle block of the smallest subtree of the block tree containing all odd cycles. Let $a$ be the articulation on the path toward the other odd cycles. Choose a vertex $v$ on this cycle at distance at least two from $a$ whose neighborhood contains an endpoint of the marked edge. When the marked edge avoids $a$, one of its endpoints has distance at least two, and this endpoint can serve as $v$. When the marked edge contains $a$, take the next vertex beyond the other endpoint, at distance two. The odd cycle has length at least five. Deleting $N(v)$ removes the marked edge on this cycle and misses every other odd cycle. The restriction of the chosen cut still attains the sum of the necessary minimum costs on those other cycles. With just one odd cycle, take an endpoint of its marked edge as $v$. In a bipartite graph restrict a proper cut for either deletion.

Finally, each triangle-free cactus has a homomorphism to the five-cycle. Map a bridge or an even cycle into an edge. Map an odd cycle of length at least five around the five-cycle, adding backtracks for every two extra steps. Rotate these maps to agree at shared articulations. If $z_i$ is the total weight mapping to position $i$, choose a five-cycle edge minimizing its endpoint sum, which is at most $2W/5$. Its product is at most $W^2/25$. The pullback of a cut with just this edge monochromatic gives the same bound on the cactus. Thus both deletion strategies meet the full target here. This block argument is a mathematical proof; the Lean file below concerns the 13-vertex obstruction.

## Verification

From the maths project root run `python3 -B TierA/Erdos23Search/CounterDeletion.py`. It enumerates independent sets, optimizes every exterior cut and every reinsertion by exact integer arithmetic, and checks both the automorphisms and their cut costs. It also checks the unequal assignment with one distinguished weight 101 and all other weights 100. Among its 182 independent deletions the smallest positive difference $25\,\mathrm{added}-p(2W-p)$ is 117,399.

From `TierA/LeafBridge` run `lake env lean CounterDeletion.lean`. Lean encodes a cut by a 13-bit mask and counts monochromatic edges by the two positive jumps. It verifies the six-edge lower bound over all cuts, checks a set of explicit exterior-cut witnesses over all nonempty independent masks, and proves the strict increment obstruction. The file also proves the weighted arithmetic implications for the perturbation and neighborhood bounds.
