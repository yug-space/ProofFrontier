# Searching for a 25-vertex counterexample to Erdős 23

A counterexample is a triangle-free graph for which **every** two-colouring leaves at least 26 monochromatic edges. Write β for the least such count. The balanced five-cycle blow-up has 125 edges and β = 25. Lean verifies that it contains 25 edge-disjoint five-cycles and that an explicit cut loses exactly 25 edges. [Sharpness proof](Sharpness.lean)

| Search | Coverage | Largest β found |
| --- | --- | ---: |
| Blow-ups and their subgraphs | Every graph mapping to a triangle-free target of order at most 15, covering 14,660,346,627 positive class-size allocations on 6,985 maximal target representatives | 25 |
| Clebsch graph | All 40,225,345,056 nonnegative allocations on its 16 vertices, reduced by automorphisms of the base | 25 |
| Two vertices added to a McKay extremizer | All 46,110,647 legal neighborhood pairs and choices for the edge between the new vertices, identifying swaps of the two new labels | 25 |
| Five vertices added to a complete five-cycle blow-up on 20 vertices | All 10,626 class-size vectors, all 14 triangle-free graphs on the five new vertices, and all legal attachments | 25 |
| Search among maximal triangle-free graphs | 93,617 distinct labeled graphs in a seeded run. The 38,515 with 61–116 edges and maximum degree at most 11 attained β = 21 | 25 |

A separate census check covered all 167,476,842 ways to delete two vertices from the 477,142 published Ramsey(3,8) graphs on 27 vertices. The largest minimum loss on a resulting 25-vertex graph was **20**. The parent graphs attained 23. [Ramsey census](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Checker](ramsey.cpp)

These families overlap. Their sizes cannot be added to count distinct graphs. The searches leave the universal 25-vertex upper bound open in Lean. [Blow-up census, witnesses and reproduction commands](blowups/README.md)

## Adding two vertices to a McKay extremizer

For each of McKay’s six 23-vertex graph6 records, the two new neighborhoods must be independent. When the two new vertices are adjacent their neighborhoods must also be disjoint. Adding allowed edges only increases the minimum loss, so it suffices to check 10,131 maximal neighborhood pairs for the two possible edge statuses. In the input order the exact worst losses are **24, 23, 22, 21, 25 and 21**. The verifier checks the input hash, cut witnesses for its upper bounds and exact lower bounds on attaining examples. Lean verifies a shorter certificate using just two old-core cuts per record, then proves the graph-theoretic conclusion. Given an induced copy of one of the six records, it constructs a bipartite subgraph with at most 25 edges removed. [Lean graph theorem](ExtensionGraph.lean) [Input and file specification](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) · [Verifier](extensions.py)

## Adding five vertices to a complete five-cycle blow-up

The induced core has five independent classes, completely joined across consecutive classes of a five-cycle. Their sizes sum to twenty. A new vertex can meet only two nonconsecutive classes, since consecutive classes are completely joined. Its allowed classes thus fit in one of five pairs, including when it meets fewer classes. Rotate the first pair to a fixed position. This leaves 625 assignments of pairs for each of the 14 possible outer graphs up to isomorphism.

For each old vertex, extend its neighborhood among the five new vertices to a maximal independent subset of its allowed neighbors. This preserves triangle-freeness. Within each class it suffices to enumerate the multiset of these neighborhoods. The five core cuts each leave exactly one class pair monochromatic, costing the product of the two class sizes. Try all 32 assignments of the new vertices for each core cut. A branch can close as soon as one fixed cut costs at most 25 even after summing the largest possible remaining cost in each unassigned class. For all 10,626 size vectors, the first cut bound closed 92,977,264 cases and left 236 for refinement. All 37,090 attachment profiles in those cases closed. On the balanced core, a separate run covered all 674,747 profiles. The balanced 25-vertex five-cycle blow-up belongs to this family and attains 25. [Five-vertex extension checker](five_extensions.cpp)

## Searching maximal graphs

The search alternates between a balanced five-cycle start and a random maximal triangle-free start. It perturbs neighborhoods or removes edges, then adds edges in pseudorandom order while preserving triangle-freeness. It favors mutations with higher exact β and sometimes accepts a lower value. Each new graph is checked for symmetry, triangle-freeness and maximality. Branch and bound computes its minimum loss. Every uncoloured vertex must lose at least the smaller of its two incident counts into the already coloured classes. The two reported record holders receive a second check over all 16,777,216 cuts up to complementation. The program prints their graph6 encodings. [Search and exact evaluator](maximal.cpp)

Run from this directory with Python 3.10+ and a C++20 compiler.

```sh
python3 extensions.py
python3 blowups/verify.py
c++ -O3 -std=c++20 five_extensions.cpp -o /tmp/erdos23-five
/tmp/erdos23-five --all-sizes
c++ -O3 -std=c++20 maximal.cpp -o /tmp/erdos23-maximal
/tmp/erdos23-maximal 20261207 240 600
```

For a 95-edge maximal counterexample satisfying the residual cut conditions, every optimal cut must have at least eight vertices on each side. If one side has eight vertices, it can contain at most three edges. Eleven exact rational certificates give these restrictions. [Hypotheses and replay](ColoredFlags/README.md)

## The unrestricted question as a quantified Boolean formula

The encoding chooses a graph, forbids all triangles, and requires **every** two-colouring to lose at least 26 edges. Fixing the colour of vertex zero removes complementary cuts. The binary adders that count monochromatic edges follow the universal colour variables in the quantifier prefix, so they may depend on the colouring. A true formula gives a counterexample. A false formula rules out every counterexample. [Generator](counterexample_qbf.py)

```sh
python3 counterexample_qbf.py 25 26 /tmp/erdos23.qdimacs
depqbf --max-secs=60 /tmp/erdos23.qdimacs
```

The 25-vertex instance has 1,817 variables and 8,538 clauses. DepQBF 6.03 returned **UNKNOWN** at the 60-second limit. On five vertices it returned SAT with a threshold of one and UNSAT with a threshold of two, recovering the sharp five-vertex bound. [DepQBF 6.03](https://github.com/lonsing/depqbf/tree/2ad3995a21b8ca2831be2534b1cb80df342b3bdf)


## Pairs deleted from the Ramsey census

The source graphs are triangle-free and contain no independent set of size eight. For every parent and every pair of deleted vertices, the program first restricts a cut of the parent to the remaining vertices. When that cut exceeds the best minimum loss seen so far, it tries single-vertex flips. If those cuts still exceed the record it computes the exact minimum by branch and bound. The lower bound at a search node includes each unassigned vertex’s least possible loss to the assigned vertices. The parent and child record holders receive an independent exhaustive Gray-code check over all cuts up to complement. The 167,476,842 pairs count deletions on representatives and can yield isomorphic graphs. Coverage is limited to subgraphs occurring in these parents. [Census description](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Compressed graph6 data](https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz)

```sh
curl -fsSL https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz -o /tmp/r38_27.g6.gz
echo '9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5  /tmp/r38_27.g6.gz' | shasum -a 256 -c -
c++ -O3 -std=c++20 ramsey.cpp -o /tmp/erdos23-ramsey
gzip -cd /tmp/r38_27.g6.gz | /tmp/erdos23-ramsey
```
