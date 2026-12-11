# Bipartization with no two disjoint odd cycles

Every triangle-free graph on $5n$ vertices with no two vertex-disjoint odd cycles can be made bipartite by deleting at most $n^2$ edges. Lean proves this at every order without an external density theorem. If a pentagon is present, deleting it leaves a bipartite graph. The linear insertion estimate handles $n≤1$ and $n≥4$. Explicit certificates at orders ten and fifteen handle the two intermediate cases. [All-orders theorem](../LeafBridge/PentagonPacking.lean) · [Small-order graph proof](SmallPentagonTransversal.md)

Every triangle-free graph on $5n$ vertices that maps to a finite triangle-free graph with no two vertex-disjoint odd cycles can be made bipartite by deleting at most $n^2$ edges. This covers subgraphs of arbitrary blowups of such targets. The Lean theorem takes the published density-tail theorem of Balogh, Clemen and Lidický as an explicit premise. In particular that external theorem does not enter the certificate on the remaining density interval. [Lean theorem](../LeafBridge/PentagonPacking.lean) · [Published density bounds](https://arxiv.org/abs/2103.14179)

If the target has no pentagon, the previously verified weighted bound is strictly below $51/2000$ in unordered loss at unit total mass. Otherwise take a pentagon. Its complement must be bipartite, since an odd cycle there would be disjoint from the chosen one. Lean expresses the packing hypothesis by requiring that for every vertex subset, that subset or its complement admits a proper two-coloring. This is equivalent to forbidding two vertex-disjoint odd cycles. [Pentagon-free theorem](../LeafBridge/PentagonTransport.lean)

## How many disjoint pentagons a counterexample would require

Let $D(G)$ count unordered edge deletions. Choose vertex-disjoint pentagons until no further pentagon fits, and let $k$ be their number. For $r=N-5k$ remaining vertices, Lean proves

$$D(G) \le \frac{51}{2000}r^2+kr+\frac{5k^2-3k}{2}.$$

The remainder has no triangles or pentagons. When reinserting a pentagon choose a cut that loses one of its five edges. Its two orientations average half the joining edges. Every remaining vertex has at most two neighbors on that pentagon, so each adds at most one to this average. Summing the insertion costs gives the formula. In particular **every maximal packing in a counterexample must have $k>N/49$**. This conclusion uses neither a catalogue nor the published density theorem. A single pentagon with bipartite complement costs at most $N-4$ deletions by the same argument, settling all multiples of five from 20 upwards in that class without a density assumption. [Packing and insertion proof](../LeafBridge/PentagonPackingDensity.lean) · [Finite graph theorem](../LeafBridge/PentagonPacking.lean)

The pentagon-free estimate comes from giving the exterior of each root's second neighborhood a biased random color, then reversing an optimal cut of that same exterior. For adjacent vertices of positive weighted degrees $x,y$, put $F(t)=2t-t^2$. Symmetrizing the two ways to root the edge gives exactly $(x-y)^2(2-x-y)/(xy)$ for the sum $(F(x+y)-F(2x))/x+(F(x+y)-F(2y))/y$. This is nonnegative. Averaging over roots and using the degree variance gives minimum ordered loss below $51/1000$ at total vertex weight one. [Lean proof of the averaging identity and cut bound](../LeafBridge/PentagonTransport.lean)

If pentagons are present, let $P$ be the probability that independently sampled vertices $r,i,j$ have $ij$ an edge and both endpoints reachable from $r$ by two-edge walks. At a strictly violating weighted maximum of ordered density $d$ and second degree moment $V$, Lean proves $225P>16-77d+202V$. In the remaining density band, $P>0.04151909$. Separately, every edge set hitting all pentagons at such a violation has ordered mass greater than $29/1000$. These bounds constrain candidate counterexamples; a saturated graph can readily exceed the probability threshold. [Weighted obstruction theorems](../LeafBridge/PentagonConflict.lean)

## Fractional vertex covers of pentagons

Assign each vertex $i$ a nonnegative price $c_i$ so that every pentagon has total price at least one. At any strict violation with vertex weights $w_i$ of total one, the same weights must satisfy $\sum_i w_i c_i>1/49$ for **every** such pricing. This includes vertex sets hitting every pentagon by taking prices zero or one. Lean also constructs the corresponding fractional packing directly. It lists pentagons of equal rational mass with total mass above $1/49$. Their combined use of each vertex $i$ is at most $w_i$. Thus more than $5/49$ of the total vertex weight is occupied, including for irrational vertex weights.

To prove the real-weight bound, replace vertex $i$ by $5\lfloor M w_i\rfloor$ copies. A sufficiently large $M$ preserves the strict violation and loses at most $5|V|$ vertices in rounding. Each disjoint pentagon in the clone graph costs at least one unit of the lifted prices. The finite packing estimate holds already when $195k\le 4N$; this margin absorbs rounding at $M>196|V|$. The result is unconditional. [Lean proof](../LeafBridge/PentagonFractionalCover.lean)

## Coordinating cuts between disjoint pentagons

On a pentagon there are five ways, up to complement, for a cut to lose exactly one edge. For a pair of pentagons in any triangle-free graph, their cut states admit a signed matching: across the five matched cuts, **each individual edge** is lost at most once. All 25,531 legal joining matrices extend to one of 220 maximal matrices, and these fall in five symmetry classes. The ten-edge join makes the average bound of two lost joining edges sharp. [Lean pair theorem](../LeafBridge/PentagonPairCoupling.lean) · [Independent enumeration](PentagonPairCoupling.py)

If the graph of interactions between pentagons is a forest, root each component and apply the matching from each parent to its child. This constructs five cuts on the entire graph. Pulling back the cuts also covers arbitrary subgraphs of blowups with unequal class sizes. The least deletion mass is at most one fifth of the edge mass. At high density the neighborhood cut supplies the sharper absolute bound, so **the original deletion theorem holds at every order for this family, without a published density estimate**. For a graph containing additional edges of total unordered mass $e$ outside the certified subgraph, the same cuts lose at most $m/5+4e/5$ on a graph of edge mass $m$. [Lean forest and perturbation theorems](../LeafBridge/PentagonForest.lean)

Three pentagons already obstruct a common five-cut scheme. On a triangle-free 35-edge graph with 15 vertices, the smallest achievable worst-edge loss probability is $5/21$ using all cuts, $5/19$ if every cut must alternate except at one edge on each pentagon, and $7/25$ if the five missed-edge positions on each pentagon must also be equally likely. Its actual minimum deletion count is six against nine allowed. This example also lies inside the unresolved density interval, since $2m/N^2=14/45$. [Examples and exact dual certificates](TriplePentagonObstruction.md)

For a cycle of $L$ interacting tiles, isolate one uniformly chosen tile and flip its cut with probability one half. All other tiles form a path. Each edge between tiles can be affected by only two choices, giving a per-edge loss bound $(L+3)/(5L)$. This is at most one quarter for $L≥12$. A second argument bounds the sum of the mean degrees in the positive-weight tiles and chooses a tile with small incident edge weight. It proves the absolute Erdős bound for $L≥10$, including graphs mapping to such templates. Both results are independent of published density estimates. [Cyclic-template proof](../LeafBridge/PentagonCycleCoupling.lean)

There is also a failure of the absolute target for a triangle-free graph on $1900=5·380$ vertices. Blow up the three-pentagon template with weights 426 on one vertex, 339 on two, 197 on four, and one elsewhere. If the template cuts on the second and third pentagons must each lose one internal edge, Lean proves that every such class-constant cut in the blowup loses at least 144,401 edges. The allowance is $380^2=144400$. One unrestricted cut loses 133,569. The ordered density is $2·712841/1900^2$, about 0.395, in the known dense range. A smaller 1,877-vertex instance has exact restricted and unrestricted costs 140,926 and 128,187. For the three different 15-vertex examples in the table, an exact replay verifies that alternating cuts still attain the absolute target at every choice of vertex weights in the middle band. The 35-edge template needs 26 conditional cut mixtures to show this. [Product-weight replay](TriplePentagonWeights.py) [Symbolic lower bound and explicit cut](../LeafBridge/PentagonAlternationBarrier.lean)

## The 40-cut certificate

Label the five anchors cyclically. Each other vertex records its shore in a bipartition of the remaining graph and its set of anchor neighbors. Triangle-freeness leaves eleven possibilities for that set: the empty set, five singletons and five independent pairs. This gives 27 types including the anchors. Two outside types can be adjacent only if they occupy opposite shores and their neighbor sets are disjoint. The universal template has 116 edges.

A distribution on 40 cuts with total integer weight 240 loses each template edge with weight at most 60. Pull back the cuts to obtain $D(G)\le m/4$, where $m$ is the unordered edge mass and $D$ is the least mass of monochromatic edges. This holds for arbitrary nonnegative vertex weights. In the unresolved density interval $2m/W^2\le 0.3197$, it gives $D\le 0.0399625W^2$. The margin is small and strictly positive. If deleting edges of total mass $e$ produces the certified structure, the estimate becomes $D(G)\le m/4+3e/4$.

The quarter is optimal for a single distribution that must serve every edge of this template. The independent Python replay gives integer edge prices summing to 80. Every cut loses price at least 20. It checks this with exact minimum cuts after fixing the five anchor bits up to complementation. These arbitrary edge prices serve as a dual certificate for that distribution problem. The original conjecture uses products of vertex weights. [Upper and lower certificate replay](PentagonPacking.py)

## Repaired neighborhood cuts

Begin with the neighborhood of a root $r$ as one shore. A vertex $i$ outside that shore gains $w_i(d_i-2c_{ri})$ on joining it, where $d_i$ is its weighted degree and $c_{ri}$ its weighted common-neighbor mass with $r$. Gains add over an independent set. The Lean proof gives the exact cut loss and a bound obtained by sampling an independent neighborhood from any distribution on a second root. [Lean proof](../LeafBridge/NeighborhoodRepair.lean)

| Order | Catalogue representatives | Strictly in-band | Root alone meets the integer bound | A root and one repair meet the bound |
|---:|---:|---:|---:|---:|
| 17 | 164,796 | 126,495 | 90,819 | 126,495 |
| 18 | 1,337,848 | 1,107,833 | 635,285 | 1,107,833 |

The census uses unit weights on the maximal triangle-free representatives, with no colorability filter. At each root it enumerates maximal independent sets, retaining the vertices with positive gain in each set. This optimizes a single repair because any independent set extends to a maximal one. The 16-vertex Clebsch graph gives losses 15, 11 and 8 after zero, one and two repairs, against an integer target of 10. A separate exact replay counts the monochromatic edges of each generated cut and checks the gain calculation. [Census implementation](NeighborhoodRepairCensus.cpp) · [Weighted and Clebsch checks](NeighborhoodRepair.py) · [Order 17 data](https://houseofgraphs.org/data/mtf/MTF_N17.g6) · [Order 18 data](https://houseofgraphs.org/data/mtf/MTF_N18.g6)

Run from the maths project root. The catalogue arguments are paths to the decompressed graph6 files.

```sh
python3 -B TierA/Erdos23Search/PentagonPacking.py
python3 -B TierA/Erdos23Search/PentagonPairCoupling.py
python3 -B TierA/Erdos23Search/TriplePentagonObstruction.py
python3 -B TierA/Erdos23Search/TriplePentagonWeights.py
python3 -B TierA/Erdos23Search/NeighborhoodRepair.py
c++ -O3 -std=c++20 TierA/Erdos23Search/NeighborhoodRepairCensus.cpp -o /tmp/repair-census
/tmp/repair-census MTF_N17.g6
/tmp/repair-census MTF_N18.g6
python3 -B verify.py erdos23-bridge
```

The recorded SHA-256 digests are `06778f56871771eaa9bf563b825ff4c7fe9b117288f10bded479b3c8254a51eb` for order 17 and `0ee4c9a686d3aad0537f4e76249dd905627b6a6ef1c64c006582ebde93f1b184` for order 18.
