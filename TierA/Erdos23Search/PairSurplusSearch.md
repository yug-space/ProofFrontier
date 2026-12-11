# The maximum independent-pair surplus can miss by one edge

A triangle-free, three-colorable graph on 375 vertices has 21,316 edges. The smallest upper bound produced by the independent-pair average is **5,626**. The Erdős target is **5,625**. An unrestricted cut loses 4,144 edges, and simply merging two classes of a proper three-coloring loses 4,654. The example rules out the single numerical criterion in the strict middle-density interval. The conjecture and approaches selecting individual cuts survive this example.

Use the 12-vertex graph6 template `KpOZKpOIKG_Y`. Its vertex multiplicities in order are `38,36,4,36,4,38,35,35,38,33,40,38`. Each type is independent and each base edge gives a complete bipartite graph. The ordered density is $42632/140625$, strictly between $0.2486$ and $0.3197$.

## The numerical certificate

For disjoint independent sets $S,T$, let $F(S,T)$ be twice the edge mass between $S,T$ minus the sum of weighted degrees in $S$, with each degree weighted by its vertex mass. The bound obtained from the three cuts is $D≤(m-F(S,T))/3$ for the unordered cut loss $D$. On an edge, the contribution to $m-F(S,T)$ is zero between $S,T$, twice its mass from $S$ to the rest, and its mass on all other edges. [Lean inequality](../LeafBridge/ThreeColorCuts.lean).

| Exact quantity | Value |
|---|---:|
| Proper three-colorings up to palette permutations | 4 |
| Independent type sets including the empty set | 138 |
| Disjoint ordered independent pairs | 10,059 |
| Maximum $F(S,T)$ | 4,438 |
| Maximizing masks for $S,T$ | 166, 89 |
| Minimum over all 2,048 type cuts up to reversal | 4,144 |
| Minimizing mask | 1,738 |

Bit $i$ of each mask records membership of type $i$. On the actual 375-vertex graph, two independent sets may each contain some clones of a type. Sample one representative independently and uniformly per type and inherit membership in $S,T$. The resulting type sets are disjoint and independent, and their expected weighted surplus equals the original surplus by summing over base edges. Lifting a best type pair proves that both maxima coincide. The same argument gives the unrestricted cut optimum even for cuts splitting types. [General cut rounding](../LeafBridge/IntegralBlowup.lean).

## Why a pentagon with light extra vertices survives

Suppose an induced subgraph mapping to a five-cycle carries mass $1-τ$, with total weight normalized to one. For each of the five type classes choose it as $S$ and its two neighboring type classes as $T$. These are valid independent sets even in the presence of zero-weight vertices outside the five-cycle portion. Let $m_H,m_C,m_O$ denote edge masses inside the portion, crossing its boundary, and entirely outside. The five surpluses sum to $2m_H-m_C$. Each inside edge contributes at both ends, and each crossing edge contributes once with a negative sign. Thus $5\max F≥2m-3m_C-2m_O$. Using $m_C≤τ(1-τ)$ and weighted Mantel $m_O≤τ²/4$ gives

$$m-\max F≤3m/5+3τ/5-τ²/2.$$

Throughout the strict middle interval $m<3197/20000$, this is below $3/25$ for $τ≤1/25$. Hence four percent of extra mass still permits the independent-pair certificate. The same star counting shows that when the entire weighted support maps to any triangle-free template on at most eight vertices, its largest star surplus is at least $2m/8$ and the criterion holds throughout this interval.

## A family approaching Petersen

On the same 12-type template use weights $(k,k,1,k,1,k,k,k,k+1,k-1,k+1,k+1)$ for integers $k≥2$. The order is $W=10k+4$, the edge count is $15k²+14k-5$, and the exact minimum of $m-F(S,T)$ is $12k²+10k-4$. The difference $25(m-\max F)-3W²$ equals $10k-148$. The criterion fails for every $k≥15$. At $k=16$ the graph has 164 vertices and its average bound of 1,076 exceeds the integer target of 1,075. At large $k$ the two small types vanish in relative weight, leaving ten equal masses on the Petersen graph with ordered density $3/10$. The replay checks an explicit isomorphism to the disjoint-pairs model of Petersen.

The replay enumerates the polynomial for every disjoint type pair. It subtracts the claimed minimum and writes the difference in powers of $k-2$. All three coefficients are nonnegative, and a pair realizes equality. It also independently cross-checks the 375-vertex surplus by the degree formula and the individual edge contributions. From this directory, run

```sh
python3 PairSurplusSearch.py
python3 PairSurplusSearch.py --self-test
```

[Exact replay](PairSurplusSearch.py)
