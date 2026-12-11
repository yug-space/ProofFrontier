# Dihedral counterexample search for Erdős 23

On the group of order $2r$ with presentation $x^r=y^2=1$, $yxy=x^{-1}$, take rotation generators $x^a$ for $a\in A$ and reflections $x^b y$ for $b\in B$. The rotation set is symmetric and excludes zero. The graph is triangle-free exactly when $A\cap(A-A)=\varnothing$ and $A\cap(B-B)=\varnothing$. Three rotation edges give the first test. A closed walk with a reflection uses two reflections and one rotation, giving the second test. Disconnected graphs are included.

At every $3\le r\le25$, the search covers all generator sets with $0.2486<(|A|+|B|)/(2r)<0.3197$. The **30,049,119** labeled generating subsets required **111,835** exact cut computations. Among the labeled subsets **73,038** give maximal triangle-free graphs. Distinct subsets can describe isomorphic graphs. These counts describe a Cayley family and do not count isomorphism classes of general triangle-free graphs.

The largest normalized minimum deletion count was $24/26^2=6/169$, below $1/25$. It is attained at $r=13$, $A=720$, $B=45$ in bit-mask notation. The table gives the maximum over the generating subsets in the band at each order.

| $r$ | Maximum loss | $r$ | Maximum loss | $r$ | Maximum loss |
|---:|---:|---:|---:|---:|---:|
| 3 | empty | 11 | 14 | 19 | 44 |
| 4 | 0 | 12 | 16 | 20 | 52 |
| 5 | 2 | 13 | 24 | 21 | 60 |
| 6 | 2 | 14 | 26 | 22 | 60 |
| 7 | 6 | 15 | 30 | 23 | 66 |
| 8 | 8 | 16 | 32 | 24 | 72 |
| 9 | 8 | 17 | 36 | 25 | 76 |
| 10 | 12 | 18 | 40 | | |

For each reflection set $B$ the implementation retains one representative modulo $b\mapsto ub+t$ for units $u$ modulo $r$. These transformations extend to group automorphisms, taking $A$ to $uA$. For a fixed representative every admissible $A$ is considered. Multiplying this count by the size of the $B$ orbit recovers the labeled count. The program constructs every graph it evaluates and tests triangle-freeness directly. A harmonic cut provides an initial upper bound. Exact branch-and-bound adds to the assigned monochromatic edges the smaller of the two assigned-neighbour counts of each undecided vertex, a lower bound valid for all completions. A separate Python implementation enumerates every assignment on a vertex cover of the 26-vertex record graph and extends each optimally over its independent complement. It checked 131,072 assignments. It also independently recounted every generating subset at orders 6 through 14. [Census](challenger_dihedral.cpp) · [Independent checker](challenger_check.py)

## Unequal weights

Let $H$ be a Cayley graph on $N$ vertices with a cut losing $b$ unordered edges, and let $w_x\ge0$ have total one. Translating this cut by a uniformly random left multiplication yields a cut losing at most $(b/N)\sum_x w_x^2$ in expectation. For each generator $s$, the original cut's monochromatic probability is independent of the starting vertex $x$. Its weighted contribution contains the factor $\sum_x w_xw_{xs}\le \sum_xw_x^2$ by the arithmetic-geometric mean inequality and permutation of $x$ by $s$. Summing those probabilities over generators gives $2b/N$ in directed units. The Lean result proves the averaging inequality and the existence of an attaining translate from the unweighted bound. [Lean theorem](../LeafBridge/ChallengerCayley.lean)

Consequently every template in this census satisfies the conjectured bound for every rational allocation of class weights with $N\sum_xw_x^2\le169/150$. This applies at arbitrary blow-up order, including unequal class sizes. This condition is equivalent to $N\sum_x(w_x-1/N)^2\le19/150$. The uniform bounds used as inputs here were checked in C++ and the two record graphs separately in Python.

## Exact fractional cut covers

In Šámal’s fractional cut-covering notation, the least maximum probability $q$ of leaving an edge monochromatic corresponds to the covering number $1/(1-q)$. The two exact covering numbers here are $13/10$ and $51/37$. [Šámal, *Cubical coloring*](https://dmtcs.episciences.org/2134)

The 26-vertex maximizer is the uniform twofold blow-up of the circulant $H=\mathrm{Cay}(\mathbb Z/13;\{4,6,7,9\})$. Mapping an upper-layer index $i$ to $i$ and a lower-layer index $j$ to $j+4$ preserves all edges. The circulant has 26 edges and minimum loss 6. Its two cuts with side masks 63 and 1325, together with all 13 translates of each, give a family of 26 cuts that leaves each edge monochromatic exactly six times. For any graph $G$ with an edge-preserving map into $H$, pull back these cuts and take the best one to get $D(G)\le(3/13)e(G)$. This settles the entire middle-density band for every graph mapping to $H$, with arbitrary class sizes or missing edges. Combining it with the published density tails proves the full conjectured bound on that family. Fixing a pentagon of $H$ to a Clebsch pentagon and propagating the allowed images along its edges empties a domain in three rounds (the checker equivalently tests the uniform twofold blow-up). Thus the family includes a graph outside the known Clebsch-homomorphism class. [Graph-level Lean theorems](../LeafBridge/ChallengerHom.lean) · [Domain and cut checker](challenger_check.py)

For the 34-vertex example below, write $q$ for the least possible maximum, over its edges, of the probability that an edge is left monochromatic by a distribution on cuts. The exact optimum is **$q=14/51$**. For the upper bound take the left translates of six bit-mask cuts with multiplicities $1,3,2,2,3,1$. Among the 408 cuts each edge is monochromatic at most 112 times. Lean checks these counts for all generators and proves $D(G)\le14e(G)/51$ on every homomorphic preimage. For a matching lower bound omit the offset-4 reflection, give each remaining reflection edge weight two, and give each rotation edge weight one. The total edge weight is 204. Independent enumeration over 16,777,216 assignments on a vertex cover gives minimum weighted loss 56. Every cut distribution therefore leaves some edge monochromatic with probability at least $56/204=14/51$. This rules out a uniform $1/4$ per-edge guarantee on that target. It also certifies the original conjecture on any graph mapping to that target with density $2e/N^2\le51/175$. [Lean upper certificate](../LeafBridge/ChallengerHom.lean) · [Exact lower certificate](challenger_check.py)

## An obstruction for pentagon-rooted Clebsch labels

On $D_{17}$ take $A=\{6,7,10,11\}$ and $B=\{0,3,4,5,8\}$. The graph is maximal triangle-free, has 34 vertices, 153 edges and minimum deletion count 36. Independent enumeration evaluated all 16,777,216 complementary cut choices on a 25-vertex cover. The remaining 9 vertices form an independent set and each can be assigned optimally. This particular reflection set is symmetric around 4, so the example also has an abelian Cayley description.

The proposed Clebsch rule compares every vertex's five adjacencies to an induced pentagon with the five adjacencies of a possible image label to the distinguished Clebsch pentagon $(0,1,5,10,2)$. The Clebsch graph uses XOR differences $1,2,4,8,15$. A zero or singleton neighbourhood fixes its image. Each double neighbourhood permits two image labels, independently for each vertex. For any assignment let $b$ count graph edges with distinct nonadjacent images and $z$ collapsed edges. The defender's five cuts have total loss $m+2b+4z$.

The graph has 3,060 pentagons, 450 through the identity. Transitivity and the dihedral symmetry of the labelled Clebsch pentagon allow the check to use those 450. Every ordered Clebsch pentagon traverses all five distinct XOR generators, whose sole nonempty dependence is their total sum. Permuting those five generators induces an automorphism, as does translating the starting point. The exact minimum total loss over all those pentagons and all permitted labels was **241**. It exceeds $34^2/5=231.2$. This rules out a proof that guarantees the required *equal average of the five cuts* by this exact-neighbourhood rule on every maximal graph in the band. Individual cuts can do better. A checked relaxed-neighbourhood label sends the root vertices to the prescribed labels and has total loss **209**, below the same threshold. [Pentagon search](challenger_pentagon.py) · [Certificate and replay](challenger_check.py)

The obstruction persists when each base vertex is replaced by $t$ independent twins. A pentagon projects injectively to a pentagon in the base, since any closed odd walk of length five in a triangle-free graph forms a five-cycle. Each vertex still has its base vertex's root neighbourhood. Independently choosing one representative per twin class divides the expected total edge score by $t^2$ and yields an admissible base labeling. Extending a base labeling constantly on twin classes gives the reverse inequality. Thus the minimum score is $241t^2$. Taking $t$ divisible by five gives instances on $5n$ vertices. These graphs satisfy Erdős's bound.

## Replay

Run from the maths repository root. Each mask uses bit $i$ for index $i$. Group vertices are ordered by the rotations $x^i$, then the reflections $x^iy$.

```sh
c++ -O3 -std=c++20 TierA/Erdos23Search/challenger_dihedral.cpp -o /tmp/erdos23-dihedral
/tmp/erdos23-dihedral 3 25
python3 -B TierA/Erdos23Search/challenger_check.py
(cd TierA/LeafBridge && lake env lean ChallengerCayley.lean && lake env lean ChallengerHom.lean)
```
