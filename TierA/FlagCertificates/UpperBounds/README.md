# Cut certificates on seven and eight sampled vertices

Every triangle-free 25-vertex graph with an edge count in **87–90 and 100–104** has a cut leaving at most **25** monochromatic edges. For every edge count from **87 through 104**, the certificates prove the unconditional upper bound of **26**. The bundle also includes a separate certification of the upper bound of 27 throughout this range using seven sampled vertices alone.

```sh
python3 TierA/FlagCertificates/UpperBounds/check_upper.py
```

The verifier uses Python, NumPy, SciPy, NetworkX and Numba. It enumerates 107 unlabeled triangle-free seven-vertex graphs and obtains all 410 eight-vertex graphs by extending each seven-vertex graph with every independent neighborhood. Explicit isomorphism checks remove duplicates. The probability distribution on eight-vertex induced subgraphs determines the seven-vertex distribution by deleting a uniformly sampled vertex. The program checks this count for every state. Each dual is evaluated in exact arithmetic and must be positive at every state of its specified order. [Verifier](check_upper.py) · [Eight-vertex enumeration and rows](eight_rows.py) · [Certificates](certificates.json.gz)

For an upper bound `b` the dual assumes that every coloring loses at least `b+1` edges. Equality rows have signed multipliers. All other multipliers are nonnegative. Every row has a nonpositive expected value under the assumption. A weighted sum with strictly positive coefficients on every state contradicts this, since the probabilities of those states sum to one. The solver supplied candidates for the multipliers. The verifier reconstructs the coefficients from the graphs. [Seven-vertex row definitions](../check.py) · [Enumeration of edge and overlap tables](../graph_tables.py)

## Rows on eight sampled vertices

Choose six roots and sample two of the remaining 19 vertices, `a` and `b`. Each additional vertex is classified by its neighborhood among the labeled roots. For each rooted graph the verifier sums over all canonical labelings. The two vertices outside the roots are unordered. An edge with zero, one or two sampled endpoints outside the roots receives weight `2`, `19` or `342`. Those weights are twice the respective inverse inclusion probabilities.

- `edge8` estimates twice the total number of edges minus twice its fixed value. Group by the isomorphism type of the six roots. The expected value for each group is zero.
- `cut8` specifies signs on the six roots and all outside neighborhood classes. Fixed signs specify colors. Sign zero uses the balanced coloring from the seven-vertex checker, with a common random color flip on all residual vertices. Its monochromatic edge probability on residual–residual edges is at most `129097/371450`. An edge with just one residual endpoint has probability one half. The row subtracts this estimated loss upper bound from the assumed lower bound `b+1`.
- `square8` assigns integer weights to the outside neighborhood classes. If their sum over all 19 vertices is `X`, then `−(X−z)(X−z−1) ≤ 0` for integral `z`. If `a` and `b` have weights `u` and `v`, unbiased estimators for `2X` and `2X²` are `19(u+v)` and `19(u²+v²)+684uv`. The program evaluates this expression on each sampled state.
- `psd8` and `consecutive8` use the overlap-count construction from the seven-vertex checker with eight sampled vertices. A rooted flag records the induced graph on the labeled roots and an unordered extension. The new blocks use four, three or two extension vertices for zero, two or four roots respectively. For each ordered pair of extensions whose union has `j` nonroot vertices, its sampling weight is the ratio of falling factorials `(25−r)ⱼ/(8−r)ⱼ`. This gives the second moment of any weighted sum of flag counts. Its negative square and its negative product of two consecutive integers provide the two row families.

Projected seven-vertex rows are summed over the eight vertex deletions. This includes the seven-vertex cut, edge-count, positive-semidefinite and consecutive-integer rows. Normalization divides each row by its largest absolute coefficient. The certificates apply directly to every graph with the stated parameters.
