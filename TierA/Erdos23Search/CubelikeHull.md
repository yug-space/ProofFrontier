# Exact reduction to weighted binary Cayley graphs

The full Erdős conjecture is equivalent in Lean to the sharp weighted cut bound on triangle-free Cayley graphs over finite binary vector spaces. The weights can be concentrated arbitrarily, including on a small subset of the ambient group. The equivalence has no external density hypothesis. The construction is the classical cubelike hull. [Lean equivalences](../LeafBridge/CubelikeHull.lean) · [Brouwer’s description of the cubelike hull](https://aeb.win.tue.nl/drg/graphs/cubelike.html)

Given a triangle-free graph $G$, give its vertices distinct coordinate vectors $e_i$ and use $e_i+e_j$ as a generator for each edge $ij$. Two coordinate vectors are adjacent in the Cayley graph exactly when the source vertices are adjacent. A triangle in the Cayley graph requires three generators whose sum is zero. Every endpoint of their corresponding source edges must then occur an even number of times, so three distinct such edges form a triangle in $G$. The full cube contains both parity classes.

Put the original weights on their coordinate vectors and zero elsewhere. This preserves total mass, density and minimum cut loss. Every coloring of the coordinate vectors extends to a linear functional over the binary field by assigning the prescribed color to each basis vector. Hence an optimal linear cut exists for these supported weights. A proof that one such cut always loses at most $N^2/25$ would settle the full original problem. The earlier uniform-weight result applies separately when every element of the ambient group has equal weight. [Exact preservation](../LeafBridge/CubelikeHull.lean) · [Uniform-weight theorem](../LeafBridge/BinaryCuts.lean)

## Why arbitrary weights need more cuts

On the seven-dimensional binary cube, take the 25 generators in the Lean certificate. No sum of two generators is a generator. Replace the zero vector by 193 independent twins, each generator by 33, and each other vector by one. The result has 1,120 vertices and 180,000 edges, with ordered density $225/784$ in the open interval $(0.2486,0.3197)$. The original allowance is $224^2=50{,}176$ edges.

| Cut family | Unordered edges left inside the two parts |
| --- | ---: |
| Best single parity test on the seven coordinates | 50,400 |
| Isolate the zero-vector class | 20,775 |
| Isolate the common kernel of parity masks 5 and 33 | 14,112 |

A parity test keeps all edges of a generator within its parts exactly when the generator lies in its kernel. Every generator contributes precisely 7,200 unordered edges after weighting. Every one of the 128 parity tests misses at least seven generators, and one attains seven. Offsetting a parity test by one swaps its shores. Thus every affine parity cut fails the original allowance on this weighting. The two explicit cuts meet it. The construction has positive mass on every vector and supplies no counterexample to Erdős #23. [Kernel-checked graph and cut counts](../LeafBridge/CubelikeCharacterBarrier.lean)

The remaining distinction is where the weight is supported. On the coordinate vectors of the hull, parity tests realize every source cut. On a general weighting of a binary Cayley graph, ordinary cuts can outperform every single parity test even in the unresolved density range.
