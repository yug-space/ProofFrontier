# Three-color cuts and abelian translation symmetry

A finite triangle-free graph with three independent color classes satisfies the Erdős bound if each class is a copy of the same finite abelian group, simultaneous translations preserve adjacency, and the weights are constant on each class. The three constants may differ. The same conclusion holds for every spanning subgraph with these weights. The proof below uses Kneser's addition theorem. Lean verifies the prime-order case directly and proves the numerical graph theorem used on every quotient. More generally, without assuming any symmetry, three independent classes of a common size $q\ge2$ suffice whenever the pair edge counts are $qX,qY,qZ$ for integers $X,Y,Z$ with $X+Y+Z\le q+1$. This graph theorem allows arbitrary nonnegative class-constant weights. [Lean proofs](../LeafBridge/ThreeColorCuts.lean) · [Kneser's theorem](https://arxiv.org/abs/1303.3539)

## Independent-set cuts for arbitrary three-colorable graphs

Let $m$ be the unordered weighted edge mass and $D$ the minimum monochromatic edge mass of a cut. For disjoint independent sets $S,T$, set
$$
g(S,T)=\sum_{s\in S}w_s[2d_T(s)-d(s)],
\qquad d_T(s)=\sum_{t\in T\cap N(s)}w_t.
$$
Then $3D\le m-g(S,T)$. Assign a three-bit label to each vertex. Use three distinct even-parity strings for the three color classes outside $S\cup T$, the fourth even-parity string for $T$, and its bitwise complement for $S$. Each coordinate gives one cut. An $S$–$T$ edge is cut in all three, an edge from $S$ to the remaining vertices in one, and every other edge in two. The formula follows by adding the losses. The construction needs a proper three-coloring only on the remaining vertices. The public Lean theorem takes a proper three-coloring of the whole graph. [Lean independent-pair inequality](../LeafBridge/ThreeColorCuts.lean)

For a fixed independent $T$, vertices whose neighbor mass in $T$ exceeds half its total weight form an independent set in a triangle-free graph. Adjacent vertices have disjoint neighborhoods. Keeping vertices with positive $2d_T-d$ gives a directly computable choice of $S$. Alternatively, use the neighborhoods of the endpoints of a random ordered edge as $S,T$. In the ordered convention $b=2D$, $d=2m$, the latter choice gives
$$3bd+4t(C_4)\le d^2+2t(P_4),$$
where homomorphism counts include repeated vertices and use the given vertex weights. The product $K_3\times C_5$ is an in-band example where this averaged inequality misses the target: it gives $b\le56/3$ against a target of $18$. The optimized independent sets have surplus 12 and give $b\le12$. For the product of $K_3$ and the Hoffman–Singleton graph with 126 extra copies of each endpoint of one edge, the single-root choice alone gives $g=17{,}780$ at total weight 402 and edge mass 20,454. [Exact product checks](ThreeColorCuts.py)

## Why simultaneous translations suffice

Index the classes by $0,1,2$ and label each vertex by its group element. Let $A,B,C$ be the allowed differences from class 0 to 1, 1 to 2, and 0 to 2, respectively. An empty difference set gives a bipartite graph. Otherwise triangle-freeness is exactly $(A+B)\cap C=\varnothing$.

Let $K$ be the additive stabilizer of $A+B$. The quotient group has order $q$. Since $A+B$ is a union of $K$-cosets, its image in the quotient stays disjoint from the image of $C$. The quotient difference graph is therefore triangle-free and projection preserves every input edge. Give each quotient vertex the total weight of its fiber; a cut upstairs pulled back from the quotient loses at most the quotient's weighted loss. Kneser's theorem gives $|\bar A+\bar B|\ge |\bar A|+|\bar B|-1$. Consequently the three positive difference sizes $X,Y,Z$ of the quotient satisfy $X+Y+Z\le q+1$. In particular $q\ge2$. [Kneser's addition theorem](https://arxiv.org/abs/1303.3539)

Write $a,b,c$ for the three weights **per quotient vertex**. There are $qX,qY,qZ$ edges between the three respective pairs of classes. Isolating one class at a time gives
$$ D\le q\min(Xab,Ybc,Zac). $$
Multiply the three separate inequalities by $c,a,b$, respectively, and add. For $W=a+b+c>0$ this gives $D\le q(q+1)abc/W$. By AM–GM, $D\le q(q+1)W^2/27$. For $q\ge13$ this is at most $(qW)^2/25$. Zero total weight is immediate.

For $2\le q\le12$, supplement the three cuts with the uniform star construction. Choose a root uniformly among the $3q$ vertices. Take $S$ to be the root and $T$ its neighborhood, then choose a random coordinate of the three-bit cut. Each edge is monochromatic with probability $h=(3q-2)/(9q)$. For a difference size $t$, set $L_t=3q/(25t)$ and $R=L_X+L_Y+L_Z$. If $R\ge1$, use just the three isolating cuts with probabilities $L_t/R$. Otherwise give the random star probability $s=(1-R)3q/2$, and give each isolating cut probability $L_t-sh$. For all 1,001 labeled positive size triples in these quotient orders satisfying $X+Y+Z\le q+1$, the probabilities are nonnegative, sum to one and satisfy $t\Pr(\text{its edge is monochromatic})\le3q/25$. Both Lean's kernel and a Python rational replay check all three inequalities for every triple. It follows that
$$D\le\frac{3q^2}{25}(ab+bc+ac)\le\frac{q^2}{25}(a+b+c)^2.$$
This proves the all-orders assertion. The quotient reduction uses the cited mathematical theorem. The replay requires only rational arithmetic. [Exact finite certificate](ThreeColorCuts.py)

As an in-band example take the group of order 13, differences $A=\{0,\ldots,6\}$, $B=\{0,1\}$, $C=\{8,\ldots,12\}$, and per-vertex weights $(5,5,1)$. There are 2,730 units of edge mass and 143 units of vertex mass. The normalized ordered density is $5460/20449$. [Numerical replay](ThreeColorCuts.py)

## Why arbitrary weights on the same templates would solve the full three-colorable case

Every finite properly three-colored triangle-free graph embeds as an induced subgraph of a triangle-free template with three classes and a common cyclic shift of prime order. Enumerate its vertices $0,\ldots,n-1$ and encode vertex $i$ by $t_i=4^i$. Choose a prime $p>3\cdot4^n$ and work modulo $p$. In each ordered pair of classes, keep the differences $t_j-t_i$ realized by input edges. Two input vertices have a prescribed difference only when their ordered pair is the original one: equality of differences rearranges to equality of two sums of two powers, whose base-four digits determine the summands. This proves the induced embedding.

If one allowed difference from class 0 to 1 plus one from class 1 to 2 equalled an allowed difference from class 0 to 2, rearrangement would give equality of sums of three powers on each side. The chosen prime prevents wraparound, and all digits are at most three. Each side has precisely one vertex from each original color class. Equality of the two multisets therefore identifies the same vertex from each class and yields a triangle in the input. The template is triangle-free.

Consequently a bound for arbitrary nonnegative weights on every such prime template would cover **every** properly three-colored triangle-free graph: push its weights to the embedded vertices and assign zero elsewhere. Conversely the prime templates belong to the three-colorable class. The class-constant hypothesis in the proved result is precisely the restriction that this embedding does not preserve.

## Catalogues and reproducibility

The following tests concern triangle-free maximal graph representatives in the strict normalized density interval $(0.2486,0.3197)$. For unit weights on each graph, the independent-pair test maximizes $g(S,T)$ exactly. A maximal independent target suffices, since extending the target can only increase each candidate contribution and target vertices themselves have nonpositive contribution. For any maximal independent source, retain precisely the vertices with positive contribution. Three-colorability is checked by deleting a maximal independent set and recognizing the bipartite remainder.

| Catalogue | All entries | Strictly in-band | In-band and three-colorable | Highest-degree star passes | Independent pair passes |
|---|---:|---:|---:|---:|---:|
| Order 17 | 164,796 | 126,495 | 60,692 | 14,351 | 60,692 |
| Order 18 | 1,337,848 | 1,107,833 | 385,046 | 36,976 | 385,046 |

The baseline $\lfloor m/3\rfloor$ certifies zero eligible graphs at either order. The star column uses integer rounding; every independent-pair test at both orders passed even before rounding. A further check considered every thirteenth order-17 catalogue entry starting at the first. Each three-colorable graph received twelve weight vectors with independent integers in $[1,30]$ from Python's seed 493. All 51,470 strictly in-band assignments passed. These are finite tests of the sufficient inequality. A targeted weighting on a 12-type graph subsequently disproved sufficiency of this test. Its 375-vertex blowup gives a best pair bound of 5,626 against an allowance of 5,625, and an explicit cut loses 4,144 edges. [Lean certificate](../LeafBridge/PairSurplusBarrier.lean) [Order 17 catalogue](https://houseofgraphs.org/data/mtf/MTF_N17.g6) · [Order 18 catalogue](https://houseofgraphs.org/data/mtf/MTF_N18.g6)

Run the pure-Python checks from the repository root with the following commands. The first invocation checks all 1,001 rational mixtures, the two graph products and the explicit orbit example.

```sh
python3 TierA/Erdos23Search/ThreeColorCuts.py
python3 TierA/Erdos23Search/ThreeColorCuts.py MTF_N17.g6 --stride 1
python3 TierA/Erdos23Search/ThreeColorCuts.py MTF_N18.g6 --stride 1
python3 TierA/Erdos23Search/ThreeColorCuts.py MTF_N17.g6 --stride 13 --weights 12
```
