# Three pentagons can obstruct a common family of cuts

Three is the smallest number of induced pentagons in a partition of a triangle-free graph for which a Clebsch homomorphism can fail. The same minimum applies to the existence of a distribution of cuts losing each edge with probability at most one fifth. Both obstructions already occur in the examples below. Each graph satisfies the Erdős deletion bound.

For a cut distribution let $q$ be its largest monochromatic probability over individual edges. In the last column the cuts must alternate around each pentagon except on one edge, and the five possible missed edges must each have marginal probability $1/5$ on each pentagon. The joint distribution may correlate the three missed edges and choose the three cut orientations arbitrarily.

| Graph | Minimum edges deleted | Unrestricted $q$ | Alternating cuts, free marginals | Alternating cuts, uniform marginals |
| --- | ---: | ---: | ---: | ---: |
| 36-edge graph | 6 | 3/13 | 1/4 | 9/35 |
| Cyclic 39-edge graph | 3 | 3/13 | 5/21 | 4/15 |
| 35-edge graph | 6 | 5/21 | 5/19 | 7/25 |

The middle-band edge-probability threshold is $800/3197$. All three graphs meet this threshold with unrestricted cuts. On the first two, alternating cuts can still meet it if the missed-edge marginals are free. On the 35-edge example, requiring alternation already exceeds it. All three exceed the threshold when the five marginal probabilities must be uniform. The conjectured absolute deletion bound here is $15²/25=9$.

## Graphs

Index the vertices by $(t,i)$ for $0≤t<3$ and $0≤i<5$. Within each layer join consecutive indices modulo five. A join specified by five integers has an edge from row $i$ to column $j$ exactly when bit $j$ of the $i$th integer is set.

* The 36-edge example uses row masks $(18,5,10,1,8)$ from layer 0 to 1, $(10,16,8,1,20)$ from layer 0 to 2, and $(4,16,5,2,1)$ from layer 1 to 2.
* The cyclic example uses the same join $(0,5,10,5,10)$ from layer $t$ to $t+1$ modulo three. Each layer sends eight edges to the next. The minimum of three deletions equals the lower bound from the three disjoint odd cycles.

* The 35-edge example uses row masks $(20,0,5,8,2)$, $(1,10,16,4,16)$ and $(9,2,4,9,20)$ in the same layer-pair order as the 36-edge graph.

## Exact checks

Represent Clebsch by the Cayley graph on four-bit vectors with generators $1,2,4,8,15$. A homomorphism on a pentagon uses all five generators once. The XOR of its five steps is zero, and the only nonempty subset of generators with zero sum is the full set. The starting point and order of the generators give $16·5!=1920$ possibilities. Translation and arbitrary permutation of the generators act by graph automorphisms, so one may fix the first pentagon. In the first two examples, fixing the first pentagon leaves two choices for each of the other pentagons. The third example leaves two and three. Every possible pair of choices violates the remaining join. For minimality, the verifier also checks homomorphisms for all 220 maximal two-pentagon joins, covering all 25,531 labeled legal patterns. Each Clebsch homomorphism gives the five cuts from its even-weight five-bit representation, where adjacent words differ in four places.

For each example, enumerating all $2^{14}$ cuts up to complementation gives the unweighted minimum in the table. The saved nonnegative integer edge weightings on the two first graphs have total 26 and minimum deletion weight 6. The third one has total 21 and minimum deletion weight 5. Taking expectations gives the unrestricted lower bounds, while the saved cut mixtures attain the matching upper bounds. To obtain a strictly positive obstruction at $q=1/5$, replace each dual edge weight $w$ by $8w+1$. The resulting minimum is at least 54 of total 244 in the first graph, at least 51 of total 247 in the cyclic graph, and at least 46 of total 203 in the 35-edge graph.

For the alternating columns the verifier checks all $5³·2²=500$ possible cut patterns up to complementation. With free marginals, the saved cut mixtures attain the fourth column. The supporting edge prices force at least 4 of weight 16, 5 of weight 21, and 5 of weight 19 respectively on every alternating cut. For uniform marginals, with edge prices $w$ and per-tile state prices $h$, every such pattern $c$ satisfies
$$
\sum_{e\text{ lost by }c} w_e \;\geq\; \sum_{t=0}^2 h_{t,s_t(c)} .
$$
The uniform marginals force the expectation on the right to be one fifth of the total state prices. All edge prices are nonnegative. Dividing by the total edge price gives the constrained lower bound. For the 36-edge example the state prices sum to 9 and the edge prices to 7, giving $9/35$. For the cyclic example the totals are 16 and 12, giving $4/15$. For the 35-edge graph they are 14 and 10, giving $7/25$. Matching cut mixtures have total multiplicities 35, 60 and 25. The verifier independently checks their tile marginals and every edge load.

Run the standard-library integer verifier from the repository root. [Proof data and verifier](TriplePentagonObstruction.py)

```sh
python -B TierA/Erdos23Search/TriplePentagonObstruction.py
```
