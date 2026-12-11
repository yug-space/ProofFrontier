# Independent sets at a weighted cut extremum

Give each vertex a nonnegative mass, with total mass one. The weighted loss of a partition is the sum of products of endpoint masses on its monochromatic edges. The Lean definition `form` counts both orientations of each edge, so its conjectured upper bound is $2/25$. The numerical examples below count each edge once.

## Restrictions on a possible counterexample

First maximize the minimum cut loss over the simplex of vertex masses. Among the maximizers choose one with greatest sum of squared masses. Every independent set $I$ of positive-mass vertices then needs at least $|I|$ minimizing bipartitions with distinct vectors of monochromatic neighbor masses on $I$. The induced graph on the positive-mass vertices is a core, meaning that every edge-preserving map from it to itself is injective. Starting with a triangle-free counterexample, one can also choose this positive core saturated. Add edges until the graph is maximal triangle-free, select the weighted extremum, and delete a zero-weight vertex if necessary. The vertex count strictly decreases at each deletion. At termination every two nonadjacent distinct vertices have a common positive-weight neighbor. Choosing the least possible order of any weighted violation before this construction also gives an induction hypothesis. Every smaller triangle-free graph satisfies the conjectured bound for all simplex weights. [Saturated positive witness](../LeafBridge/SaturatedPeak.lean)

The rank and core results hold for arbitrary finite simple graphs. Triangle-freeness enters when restricting the possible cores for the conjecture. [Weighted extremum](../LeafBridge/WeightedExtremum.lean) · [Rank and cut count](../LeafBridge/IndependentRank.lean) · [Core theorem](../LeafBridge/SupportCore.lean)

For the cut count, let a tight cut contribute its vector of monochromatic neighbor masses on $I$. The map taking a vector of changes on $I$ to its total mass change and all its tight-cut scalar products is injective. A vector in its kernel would preserve all tight cut losses exactly under a sufficiently small transfer, because $I$ has no internal edges. One choice of sign increases the squared mass, contradicting its maximum. With exactly $|I|-1$ tight cuts the map would be an isomorphism. Taking the inverse image of a zero mass change and unit increases in all cut rows then contradicts maximality of the minimum cut loss.

For the core theorem, transport each mass to its image under an endomorphism. Every cut of the transported weighting has loss at least that of its pullback on the original weighting. If two positive-mass vertices have the same image, adding their masses strictly increases the sum of squared masses, giving the contradiction.

On the existing 17-vertex template with total mass 85, hold all coordinates outside $I=\{1,3,4,11,15\}$ fixed. The original weighting has loss 165. The maximum loss on this slice is $2351/11$, attained at masses $(127,29,4,71,0)/11$ on $I$. Its four positive coordinates have a matrix of tight-cut rows and a mass row of rank four. The checker minimizes exactly over all 2,048 outside bipartitions, completes the cut independently on $I$, and checks a rational dual combination of four rows bounding every weighting on the slice. The conjectured upper bound is 289. [Exact primal and dual](independent_face_certificate.py)

## A Clebsch extension with a sharp cut cover

Represent the Clebsch graph by the 16 even binary strings of length five, adjacent at Hamming distance four. Its maximal independent sets are its 16 neighborhoods and 40 sets of size four. Form a triangle-free graph $H$ by adjoining one independent vertex adjacent to each of the 40 four-sets. Its 40 original edges and 160 new edges form two separate orbits under even translations and coordinate permutations.

Two explicit cuts have monochromatic counts $(8,48)$ and $(15,30)$ on the two orbits. Average each cut over those automorphisms and mix the results with probabilities $15/23$ and $8/23$. Every edge is monochromatic with probability $6/23$. Pullback through a homomorphism and averaging show that every graph mapping into $H$ has a cut with loss at most $6m/23$, which gives the conjecture when $2m/n^2\le23/75$.

The coefficient is sharp for this template as a per-edge probability bound. Give each original edge weight 18 and each new edge weight 7. Enumerating the 32,768 core bipartitions and completing each one optimally gives minimum loss 480 out of total weight 1,840. In particular $H$ cannot map into the Clebsch graph, whose uniformly randomized coordinate cuts give per-edge loss $1/5$. [Exact orbit, cut and dual verifier](clebsch_independent_extension.py)

An independent extension of an arbitrary Clebsch graph core also maps into $H$. Each added vertex has an independent neighborhood in the core. A four-set containing that neighborhood gives an image among the added vertices of $H$. If the neighborhood lies in an original Clebsch neighborhood, map the vertex to its center. Independent extensions of partial cores with a given map into Clebsch also admit this argument when each added vertex's neighbor images form a Clebsch independent set.

## Verification

From this directory run `python independent_face_certificate.py` and `python clebsch_independent_extension.py`. Both use only the standard library.
