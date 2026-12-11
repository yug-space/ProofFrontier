# Local stability around a five-cycle partition

Let a finite triangle-free graph have nonnegative vertex weights with total mass $W>0$. Partition its vertices into five classes of equal mass $L=W/5$, in cyclic order. A **wrong edge** joins vertices in the same class or in nonconsecutive classes. Write $I_u$ for the same-class neighbor mass of vertex $u$ and $C_u$ for its nonconsecutive-class neighbor mass. If $5I_u+6C_u\le L$ at each positive-weight vertex, some cut loses at most $W^2/25$ unordered weighted edges. In particular, total wrong-neighbor mass at most $L/6$ suffices for arbitrary classes, and internal wrong neighbors alone may have mass $L/5$. This holds at every order and uses no published density bounds. [Lean proofs](../LeafBridge/PairSurplusCuts.lean)

## The missing edges pay for wrong edges

Let $K$ consist of all intended edges between cyclically consecutive classes. Let $B$ be the unordered weight of edges in $G$ outside $K$, and $H$ the unordered weight of edges in $K$ missing from $G$. Suppose each class has mass at least $L$, and let $b_u$ and $h_u$ be the wrong and missing neighbor masses at $u$.

For a wrong edge $uv$, its endpoints' two labels have a common adjacent label in the five-cycle, including when they coincide. The two vertices have disjoint neighborhoods in this common class because $G$ is triangle-free. Hence $h_u+h_v\ge L$. If $q b_u\le L$ for all $u$, summing over wrong edges yields
$$
L B\le\sum_u w_u b_u h_u\le(L/q)\sum_u w_u h_u=(2L/q)H.
$$
The formal incidence bound works for any template for which a wrong edge's endpoints have at least $L$ of common intended neighbor mass. [General charging inequality](../LeafBridge/PairSurplusCuts.lean)

Take the five cuts of the five-cycle that each leave exactly one of its edges monochromatic. Every edge in $K$ is lost once over the five cuts. Each chord is lost three times. A within-class edge is lost five times. For equal masses, the total intended edge weight is $5L^2$. The sum of the five cut losses is at most $5L^2-H+5B$, or $5L^2-H+3B$ for independent classes. The incidence bound with $q=10$ or $q=6$ gives a first bound. For unequal classes the same Lean argument bounds the sum by the total intended edge weight under the same local conditions. [Five-cut count](../LeafBridge/PairSurplusCuts.lean)

## Unequal masses

For arbitrary positive class masses $a_0,\ldots,a_4$, choose the cut losing cyclic pair $i,i+1$ with probability
$$
p_i=\frac{1/(a_i a_{i+1})}{\sum_j 1/(a_j a_{j+1})}.
$$
The complete intended template loses in expectation the harmonic mean of the five products $a_i a_{i+1}$. This is at most their geometric mean $(\prod_i a_i)^{2/5}$, at most $W^2/25$ by AM–GM. Put $p_*=\min_i p_i$ and $L=\min_i a_i$. Each missing edge saves probability at least $p_*$, while a wrong edge costs at most one. Thus the same incidence calculation proves the conjectured bound when $2b_u\le p_*L$ at every vertex. With independent classes, each chord is cut by two of the five cuts, so the condition improves to $2(1-2p_*)b_u\le p_*L$. Lean verifies both nonuniform cut guarantees. The theorem also gives a condition using only the largest and smallest class masses: when all masses lie in $[L,M]$, every wrong neighbor mass of at most $L^3/(10M^2)$ suffices. Indeed $p_*\ge L^2/(5M^2)$. [Harmonic stability proof](../LeafBridge/PairSurplusCuts.lean)

## Sharper charge for internal edges

A within-class wrong edge has two common intended neighbor classes. Its endpoints have at least $2L$ in missing neighbor mass between them. A chord has one common class, while its loss probability is at most $1-2p_*$. Give a within-class edge the rate $1/2$ and a chord the rate $1-2p_*$. Every wrong edge's loss probability multiplied by $L$ is at most its rate times the sum of the missing neighbor masses at its endpoints. Summing and collecting by vertex shows the expected wrong-edge loss is at most $p_*H$ provided
$$
I_u+2(1-2p_*) C_u\le p_* L
$$
at each vertex of positive weight. Since missing edges save at least $p_*H$, the expected loss is bounded by the harmonic mean above. For equal masses $p_*=1/5$, giving $5I_u+6C_u\le L$. For unequal masses, $p_*\le1/5$ also gives the simpler sufficient condition $2(1-2p_*)(I_u+C_u)\le p_*L$ without a restriction on internal edges. Whether all potential counterexamples can be controlled by a mixture of these or other cuts remains open. [Refined harmonic and balanced theorems](../LeafBridge/PairSurplusCuts.lean)

## Connected examples in the middle density interval

Begin with five classes of size $L$ divisible by four and index each class by the cyclic group of order $L$. Between consecutive classes join indices $x,y$ when $y-x$ is one of $0,\ldots,3L/4-1$. This gives $15L^2/4$ edges. Choose $r$ vertices of class zero, keep the original edges of just one of them, and delete the original edges at the other $r-1$. On these $r$ vertices place a connected triangle-free graph $F$. Only the distinguished vertex joins $F$ to the other classes. The result is connected and triangle-free. It contains $F$ and has
$$
15L^2/4-(r-1)3L/2+|E(F)|
$$
edges. Its maximum wrong degree is $\Delta(F)$. Taking $L\ge100r$ meets the local condition and gives an ordered density between $0.2988$ and $0.300004$, inside the unresolved interval. Connected triangle-free graphs $F$ can have arbitrarily large chromatic number.

For a smaller explicit example, take $F$ to be the 11-vertex Grötzsch graph obtained by applying Mycielski's construction to the five-cycle, and use $L=52$. The resulting graph has 260 vertices, 9,380 edges, ordered density $18760/67600$, and maximum wrong degree five. A direct adjacency check confirmed triangle-freeness and connectivity; all $3^{11}$ three-color assignments fail on the embedded Grötzsch graph.

## Independent pairs with a partially colored remainder

For disjoint independent sets $S,T$, write $g=\sum_{s\in S} w_s(2d_T(s)-d(s))$. Let $E_3$ be the unordered mass of monochromatic edges in any assignment of three labels to the vertices outside $S\cup T$. Then the minimum unordered deletion mass satisfies
$$3D\le m-g+2E_3.$$
The two sets receive opposite strings in the binary cube of dimension three. The other vertices receive three different even-parity strings according to their labels. Each monochromatic remainder edge contributes exactly two more losses across the three coordinate cuts. In particular $3D\le m-g$ whenever the remainder is three-colorable. The whole graph can have higher chromatic number. [Lean residual-error and three-colorable-remainder theorems](../LeafBridge/PairSurplusCuts.lean)
