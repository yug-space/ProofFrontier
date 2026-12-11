# Arbitrary weights on five vertices of the 34-vertex dihedral template

Let every vertex of the template `dihedral(17, 3264, 313)` outside a set of five vertices have a common weight $t\ge0$. Assign each of the five vertices an arbitrary nonnegative real weight, including zero. There is a cut whose total monochromatic edge weight is at most one twenty-fifth of the squared total vertex weight. With integer weights the same cut gives the corresponding bound for the blowup. The result allows any choice of the five vertices. It also covers fewer exceptions by giving the remaining designated vertices weight $t$.

## Coverage

| Exception set | Orbits | Sets | Finite witness |
| --- | ---: | ---: | --- |
| Any four vertices | 380 | 46,376 | One cut per orbit |
| Five vertices inducing a bipartite graph | 2,055 | 275,196 | One cut per orbit except 63 orbits with rational mixtures |
| Five vertices inducing a pentagon | 25 | 3,060 | One rational mixture per marked edge |
| All five-vertex sets | 2,080 | 278,256 | Every set covered |

The checker verifies 136 explicit graph automorphisms. It constructs each orbit, checks disjointness, and counts its elements. The final totals are the binomial coefficients for the 34 template vertices.

## Bipartite exception sets

Write $k$ for the number of outside vertices and $Y$ for the total exceptional weight. Every cut in a witness properly colors the exceptional subgraph. Under the witness distribution, let $q$ be the expected number of outside monochromatic edges and $p$ the largest expected number of outside monochromatic neighbors of an exceptional vertex. The expected loss is at most $qt^2+ptY$.

For $t>0$ put $u=Y/t$. We need $(k+u)^2-25(q+pu)\ge0$ on $u\ge0$. If $25p\le 2k$, the minimum is at zero and the certificate checks $25q\le k^2$. Otherwise the minimum is at $u=(25p-2k)/2$, giving $25p^2+4q\le4kp$. For $t=0$ the loss vanishes. Some cut in the distribution has at most the expected loss.

## Pentagons

Label the cycle consecutively. Choose an edge minimizing the sum of its endpoint weights, then rotate the cycle so this edge is $01$. Write $Y$ for the sum of the five exceptional weights. The sum of all five endpoint sums is $2Y$, so $y_0+y_1\le2Y/5$ and $25 y_0y_1\le Y^2$.

The distribution for the marked edge has $01$ as its unique internal monochromatic edge in every cut. It has expected outside loss coefficient $q\le29^2/25$. Write $b_i$ for the expected number of monochromatic outside neighbors of cycle vertex $i$. The certificate verifies

$$
25\sum_i b_i y_i \le 58Y
$$

on the entire cone where edge $01$ minimizes endpoint sum. For $Y>0$, the slice $Y=1$ is a bounded polytope with five nonnegativity inequalities and four endpoint-sum inequalities. Every vertex is determined by the sum equality and four linearly independent active inequalities. The checker tries all 126 choices using rational Gaussian elimination, discards singular or infeasible solutions, and checks the linear inequality at each of the eight distinct vertices. At $Y=0$ the inequality holds trivially.

Multiplying by the background contributions and adding the internal product gives $25\,\mathbb{E}[\mathrm{loss}]\le29^2t^2+58tY+Y^2=(29t+Y)^2$. At least one cut attains this bound.

## Replay

Run from the maths project root with a standard Python 3 interpreter and assertions enabled.

```sh
python3 -B TierA/Erdos23Search/counter_exception_faces.py
python3 -B TierA/Erdos23Search/counter_pentagon_faces.py
```

Both checkers read the neighboring compressed JSON certificates and calculate the edge counts from the graph. Each cut is encoded by the integer bit mask of its first side. The positive integer beside it gives its multiplicity in the mixture. Optional regeneration uses SciPy to propose cuts and retains proposals only after verifying the rational bounds. Run the first script with `--generate 4` or `--generate 5`, and the second with `--generate`.

Lean proves the scalar implications for both kinds of witness. Its theorem `pentagon_cone` also proves directly that the eight ray inequalities imply the cross-term bound for every real weight vector on the cone. The orbit and cut counts are checked in Python, which independently derives the eight vertices by rational Gaussian elimination. [Lean proofs](../LeafBridge/CounterExceptionFaces.lean) The resulting theorem applies to this template with at most five exceptional vertices. Arbitrary reweightings of all 34 vertices and the general Erdős problem remain open in this work.
