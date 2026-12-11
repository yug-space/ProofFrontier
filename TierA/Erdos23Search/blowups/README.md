# Blow-up search for Erdős 23 on 25 vertices

The search found that **25 monochromatic edges suffice whenever the graph maps homomorphically to a triangle-free graph on at most 15 vertices**. It also checked every blow-up of the 16-vertex Clebsch graph on 25 vertices. The evidence here is a finite C++ computation. The universal 25-vertex conjecture requires additional cases.

A homomorphism sends adjacent vertices to adjacent vertices. Its nonempty fibers are independent sets. Completing all allowable edges between those fibers gives a supergraph on the same 25 vertices. We can also add edges to the target until it is maximal triangle-free. A cut of either supergraph gives an upper bound for the original graph, since removing edges can only decrease the number of monochromatic edges. Thus it suffices to test positive class sizes summing to 25 on every maximal triangle-free target of each possible image order.

For a base edge \(uv\), a monochromatic pair of classes contributes \(w_uw_v\) edges. An optimal cut can color each entire class uniformly. Holding the other classes fixed, every vertex in a class incurs the same cost on either given side, and the class has no internal edges. Moving the whole class to its cheaper side preserves optimality, and repeating this step keeps previously treated classes uniform.

## Exhaustive base census

For orders 1–13, we enumerated one representative per isomorphism class with nauty 2.8.9 `geng -qt n`. A triangle-free graph is maximal exactly when every pair of nonadjacent vertices has a common neighbor. For orders 3–13, we canonicalized both the resulting list and the House of Graphs list with `labelg` and checked equality of the sets. For orders 14 and 15 we used the published House of Graphs lists directly. Both files contain one representative per class. The SHA-256 digests of the original order-14 and order-15 downloads are respectively `c7b1fe8c93da7168450b61732f75be5498601fa3118cafba842d96a0b51202a4` and `1e504f8b2abe97907012502b8ad74d8133514ed65e14f4a8700f06ccc2edb6d5`. [nauty](https://pallini.di.uniroma1.it/) · [House of Graphs inventory and generation references](https://houseofgraphs.org/MTF) · [Order 14 graph6](https://houseofgraphs.org/data/mtf/MTF_N14.g6) · [Order 15 graph6](https://houseofgraphs.org/data/mtf/MTF_N15.g6)

Each base of order \(k\) contributes exactly \(\binom{24}{k-1}\) ordered positive allocations. Counts below refer to allocations on representatives. Different allocations and bases can give isomorphic 25-vertex graphs.

| Target order | Maximal bases | Allocations tested | Largest minimum deletions |
|---:|---:|---:|---:|
| 1–4 | 5 | 4,349 | 0 |
| 5–8 | 23 | 4,470,510 | 25 |
| 9 | 16 | 11,767,536 | 25 |
| 10 | 31 | 40,532,624 | 25 |
| 11 | 61 | 119,636,616 | 25 |
| 12 | 147 | 366,933,168 | 25 |
| 13 | 392 | 1,060,029,152 | 25 |
| 14 | 1,274 | 3,180,087,456 | 25 |
| 15 | 5,036 | 9,876,885,216 | 25 |
| **Total** | **6,985** | **14,660,346,627** | **25** |

Each tab-separated row of [census.tsv](census.tsv) records the graph6 base, its maximum over all positive allocations, and one attaining weight vector in graph6 vertex order. The checker fixes the last vertex's color and enumerates all remaining base colors. To check that a weight vector cannot improve the current maximum, it suffices to find one cut with cost at most that maximum. When the vector improves the record, the checker computes the minimum over all cuts. Each recorded maximizer receives a second pass through every cut.

## Four named bases

| Base | Nonnegative allocations covered | Maximum | Positive allocations | Positive maximum |
|---|---:|---:|---:|---:|
| 8-vertex Möbius ladder | 3,365,856 | 25 | 346,104 | 21 |
| Petersen | 52,451,256 | 25 | 1,307,504 | 19 |
| Grötzsch | 183,579,396 | 25 | 1,961,256 | 21 |
| Clebsch | 40,225,345,056 | 25 | 1,307,504 | 20 |

The Möbius ladder has cycle edges and opposite-vertex edges in cyclic order. A maximizing allocation is `0,0,0,5,5,5,5,5`. The Petersen graph uses lexicographically ordered pairs from five points, with disjoint pairs adjacent. The Grötzsch graph is the Mycielskian of the five-cycle. [Douglas West’s graph constructions](https://dwest.web.illinois.edu/igt/newprob.html) · [Mycielski graphs](https://mathworld.wolfram.com/MycielskiGraph.html)

The Clebsch base has vertices numbered 0–15. Edges join vertices whose bitwise XOR is 1, 2, 4, 8 or 15. The checker verifies that its eight generating permutations preserve adjacency. Their action partitions the 65,535 nonempty supports into 150 orbits. The checker tested 107,534,456 positive assignments on those support representatives and recovered the total in the table by summing over orbit sizes. A maximizing allocation is `5,5,0,5,0,0,0,5,5,0,0,0,0,0,0,0`. [Clebsch graph as folded cube](https://mathworld.wolfram.com/ClebschGraph.html)

## Reproduce

Run these commands in this directory. By default, Python checks the archived digest, counts, weight constraints, and an extremal witness for each order using an independent implementation of cut enumeration.

```sh
python3 verify.py
python3 verify.py --orders 9 10 11 12 --replay
python3 verify.py --replay
```

Pass the local nauty 2.8.9 executables to regenerate from all triangle-free graphs up to order 13. The optional comparison with House of Graphs fetches its small graph6 files. The following command performs both checks for the selected orders.

```sh
python3 verify.py --orders 9 10 11 12 --geng /path/to/geng --labelg /path/to/labelg
```

The named-base searches are independently reproducible with a C++17 compiler.

```sh
c++ -O3 -std=c++17 blowup_search.cpp -o /tmp/erdos23-blowups
for base in Mobius8 Petersen Groetzsch ClebschAll
do
    /tmp/erdos23-blowups "$base"
done
```
