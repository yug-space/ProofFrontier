# Unequal weights on the 34-vertex dihedral template

Let $H$ be the triangle-free graph on two copies of the integers modulo 17. Within either copy its edge differences are ±6 and ±7. Vertex $i$ of the first copy joins vertices $i+b$ of the second for $b$ in {0, 3, 4, 5, 8}. An edge $uv$ has weight $w_u w_v$. We ask whether some cut has monochromatic weight at most the square of the total vertex weight divided by 25.

## An exact family of unequal blow-ups

Choose any induced pentagon $C$ of $H$, a nonnegative baseline $t$, and independent nonnegative excesses $y_i$ for its five vertices. Give every vertex weight $t$ and add $y_i$ to the five indicated vertices. **All these weights satisfy the conjectured bound.** There are 3,060 choices of pentagon and the result permits arbitrary real weights. At $t=0$, equal pentagon weights attain equality.

Write $Y=Σ_i y_i$. Choose a pentagon edge $e=ij$ minimizing $p=y_i+y_j$. The five adjacent pair sums add to $2Y$, giving $p≤2Y/5$ and $y_i y_j≤p²/4≤Y²/25$.

For each of 25 pentagon orbits and each of the five choices of $e$, the saved mask specifies a cut with at most 46 monochromatic edges. The only monochromatic edge in $C$ is $e$. In the full graph, the monochromatic degrees of its endpoints are at most 3 and those of the other three pentagon vertices at most 2, or the bounds are 5 and 1 respectively. Thus the term linear in $t$ is bounded by $t(2Y+p)$ or $t(Y+4p)$. Both are at most $13tY/5$. The total monochromatic weight satisfies

$$D ≤ 46t² + 13tY/5 + Y²/25 ≤ (34t+Y)²/25.$$

This also proves the conjectured bound after adding arbitrary nonnegative amounts to any of the 34 vertices, provided their total $r$ satisfies $27r≤t$. Use the same cut. Each unit of extra mass sees at most $9t+Y$ incident baseline mass because the template is 9-regular. Edges among the new masses add at most $r²/2$. Substituting in the preceding inequality gives $25(D+r(9t+Y)+r²/2)≤(34t+Y+r)²$. This last step uses the sharper first upper bound for $D$. For $t>0$ this includes full-dimensional neighborhoods in the weight simplex.

The standard-library Python verifier checks all 125 masks against the template, validates 136 graph automorphisms and accounts for every induced pentagon exactly once across the orbits. Lean checks the minimum-pair argument and the real polynomial implication given the two cut inequalities. The finite graph and orbit enumeration run in Python. [Cut masks](challenger_pentagon_weights.json) · [Verifier](challenger_weighted_verify.py) · [Lean proof](../LeafBridge/ChallengerPentagonWeights.lean)

## Searching the remaining density band

A separate experiment used local constrained optimization of vertex weights, with exact cut separation after rounding class sizes to total 10,000. Twelve starts of up to eighteen rounds produced 228 distinct weight vectors. Of these, 175 had ordered edge density strictly between 51/175 and 0.3197. The highest minimum deletion fraction **among those 175** was 2,883,075/100,000,000 = 0.02883075. Its graph has 15,906,018 edges. A second exact algorithm fixed the cut on the complement of an independent set and examined all 8,192 assignments up to complementation, recovering the same optimum. The remaining part of the 33-dimensional normalized weight simplex is unresolved. The local optimizer supplies candidate weights and gives no upper bound on that remaining region. [Search](challenger_weighted_search.py) · [Exact cut solver](challenger_weighted_cut.cpp)

For integer blow-ups, optimizing over colors of template classes gives the exact minimum even if a cut may split a class. Once the other classes have fixed colors or color proportions, the objective is affine in the split of a given class. Moving to its better endpoint therefore yields a monochromatic class without increasing the objective. Applying this to every class proves the reduction.

Run the following from the repository root.

```sh
python -B TierA/Erdos23Search/challenger_weighted_verify.py
clang++ -std=c++20 -O3 -Wall -Wextra -Werror TierA/Erdos23Search/challenger_weighted_cut.cpp -o /tmp/challenger-weighted-cut
uv run --no-project --with scipy --with numpy --with threadpoolctl python -B TierA/Erdos23Search/challenger_weighted_search.py /tmp/challenger-weighted-cut --runs 12 --rounds 18 --seed 2317
(cd TierA/LeafBridge && lake env lean ChallengerPentagonWeights.lean)
```
