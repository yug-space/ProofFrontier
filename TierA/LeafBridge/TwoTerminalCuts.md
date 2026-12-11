# Two-terminal cuts in Erdős #23

## What a counterexample would force

Any finite counterexample would yield a saturated positive weighted extremum by `SaturatedPeak.from_bad`. In every such extremum, deleting any specified pair of vertices leaves a graph of radius at most two. Indeed, the existing `DominatingPair.no_pair` theorem gives a surviving vertex with no neighbor in the pair. Every surviving vertex at distance two from this center has a shortest path whose intermediate vertex also survives. This proves connectivity even when the separator might isolate a singleton.

## Partial 2-trees

`WidthTwo` records a supergraph and an ordering in which each vertex has at most two earlier neighbors, and any two earlier neighbors are adjacent in the supergraph. Under this explicit certificate, every triangle-free input maps into the Clebsch graph. A completion edge belonging to the input maps to an edge. Each remaining completion edge maps to a distinct nonadjacent pair. A finite table of Clebsch vertex pairs extends the mapping one vertex at a time. The sharp weighted deletion bound then follows from the five character cuts and the neighborhood bound, for all normalized nonnegative weights and without external density estimates.

The Clebsch target for this family was already known. Beaudou, Foucaud and Naserasr proved the more general projective-cube homomorphism theorem for graphs excluding a complete four-vertex minor. The Lean theorem uses a supplied completion order. Converting a minor-exclusion hypothesis into this order is outside its formal statement. [Published paper](https://doi.org/10.1016/j.jctb.2017.01.001)

## Gluing certificates

Five equally weighted cuts certify a graph here if every edge is monochromatic in at most one cut. Two such certificates glue across a pair of terminals whenever the two certificates give the same number of terminal agreements. Permute the cut indices to align the agreement sets, then reverse individual cuts to align the first terminal. The second terminal aligns in every cut as well.

When the terminals are adjacent, the agreement condition is automatic after normalizing each certificate. Keep four coordinates of each binary cut word and choose its remaining bit to give even parity. Every former edge at Hamming distance four or five now has Hamming distance exactly four. The even five-bit words with this edge relation give the Clebsch graph. The Lean proof encodes them as the sixteen four-bit Clebsch labels. In particular, admitting five such cuts is equivalent to admitting a Clebsch homomorphism. The existing `PentagonForest.weighted` and `PentagonForest.finite` take the resulting global certificate directly.

## A limit at three separator vertices

Starting from a properly k-colored triangle-free graph, add one anchor for each color and join each input vertex to its color anchor. Add a center adjacent to all anchors. Complete this graph to a maximal triangle-free supergraph. No input vertex can become a neighbor of the center because they already share its color anchor. Deleting exactly the k neighbors of the center isolates it from the input. Every universal sharp weighted bound for these maximal degree-k hosts therefore implies the bound for all properly k-colored inputs, by giving the added vertices zero weight. At k = 3 this includes the general tripartite case.

These restrictions leave the general Erdős conjecture open.
