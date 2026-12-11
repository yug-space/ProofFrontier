# Odd-cycle transversal mass and large independent sets

Let the nonnegative vertex weights of a triangle-free graph sum to one. Write $D$ for the minimum lost weight of unordered edges in a cut and $b=2D$ for its ordered version. An odd-cycle transversal is a vertex set $T$ whose deletion leaves a bipartite graph.

The following bounds have Lean proofs.

- An independent set of mass at least $59/100$ implies $D\le 1/25$.
- An odd-cycle transversal of mass at most $8/59$ implies $D\le 1/25$, improving $2/15$.
- At a positive optimal weighting, every odd-cycle transversal has mass at least $2b$. A hypothetical positive optimum with $D>1/25$ therefore requires every transversal to have mass strictly above $4/25$.

- At a positive optimum, adjacent vertices satisfy $d_i+d_j≤1-2b$. For any matching $M$ inside a transversal, its mass is at least $2b+4b∑_{ij∈M}\min(w_i,w_j)$. Lean proves the stronger version for fractional matchings with vertex capacities $w_i$.

[Lean statements](../LeafBridge/TransversalSharpen.lean) · [Base incidence argument](../LeafBridge/TransversalMass.lean) · [Stationary cut flow](../LeafBridge/StationaryCuts.lean)

## Large independent sets

Let $A$ be independent of mass $a$, and let its complement $C$ have mass $q=1-a$. Deleting all edges inside $C$ gives one cut. Assume its unordered cost $K$ exceeds $1/25$. Mantel's bound gives $q>2/5$.

Choose a maximum weighted degree vertex of the induced graph on $C$. Its neighborhood $P$ is independent. Write $Q=C\setminus P$ and let $p$ be the mass of $P$. Summing degrees over $Q$ gives $K+e(Q)\le p(q-p)$. Thus the partition $P,Q$ loses at most $t=q^2/4-K$ in $C$. The mass of missing pairs between $P,Q$ is $p(q-p)-K+e(Q)\le 2t$.

For $x\in A$ write $u,v$ for its neighbor masses on these shores. Every pair contributing to $uv$ is missing by triangle-freeness. Thus $uv\le2t$, and the cheaper shore for $x$ costs at most $\sqrt{2t}$ times its weight. Since $A$ is independent, the choices are simultaneous. This gives $D\le t+a\sqrt{2t}$.

For $2/5<q\le 409/1000$, we have $t<0.001821$, $\sqrt{2t}<0.061$, $a<0.6$. For $409/1000<q\le41/100$, we have $t<0.002025$, $\sqrt{2t}<0.064$, $a<0.591$. Both bounds give $D<1/25$. The Lean proof uses rational arithmetic and avoids square roots.

If a transversal has mass at most $8/59$, its degree sum is at most $(8/59)(59/100)=2/25$ unless it contains a vertex of larger degree. In the latter case that vertex's neighborhood is the required independent set. At a positive optimum the stationary cut flow gives every independent set mass at most one half, hence all degrees are at most one half. The degree-sum bound on $b$ then gives $2b\le w(T)$.

For the matching bound, the neighborhoods of any adjacent vertices $i,j$ form the shores of an induced bipartite subgraph. Its complement is a transversal, so $d_i+d_j≤1-2b$. The deficits $1/2-d_i$ are nonnegative everywhere and sum to at least $2b$ along every edge. Summing these edge inequalities against a fractional matching in $T$ bounds how much of the degree sum in $T$ can reach one half. In particular, if $T$ contains an edge of positive endpoint weights, its mass is strictly above $2b$.

## Where the original two estimates fail

Two ordinary blowups of the triangle-free 11-vertex template from [PrismSeparation](PrismSeparation.py) have transversals smaller than one fifth. For every possible choice of transversal the estimate that charges half its distinct incident edges exceeds the Erdős target. Every cut around a single open neighborhood also exceeds the target.

| Vertices | Edges | Minimum transversal | Half the smallest edge incidence | Best neighborhood cut | Target floor | True minimum |
|---:|---:|---:|---:|---:|---:|---:|
| 52 | 431 | 10 | 110 | 110 | 108 | 78 |
| 134 | 2,835 | 24 | 720 | 719 | 718 | 497 |

The two ordered densities are $431/1352$ and $2835/8978$. The 134-vertex example gives a barrier already at transversal fraction $12/67\approx0.17910$ for these estimates. The unrestricted optimum is below the target on both graphs.

To replay, run `python3 TransversalThreshold.py` from this directory. It checks all binary cuts, every possible transversal, all open neighborhoods and triangle-freeness on the template with the displayed positive integer multiplicities. Any clone transversal completely deletes a set of types meeting all odd cycles on the template. Otherwise a surviving representative of each type of a remaining odd cycle realizes that cycle in the blowup. Partial deletions only add incident edges and vertices to the transversal. Neighborhood cuts are constant on types. For unrestricted cuts, choosing one representative per type can only improve the minimum. [Exact replay](TransversalThreshold.py) · [Representative rounding in Lean](../LeafBridge/IntegralBlowup.lean)
