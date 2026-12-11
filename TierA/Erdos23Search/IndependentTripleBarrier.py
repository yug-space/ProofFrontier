"""Exact independent-triple endpoint and closed-facet cut certificates."""
from fractions import Fraction as F
from itertools import combinations


def endpoint_rows(n, edges, terminals, background, mass):
    assert len(set(terminals)) == 3 and len(background) == n and all(background[v] == 0 for v in terminals)
    assert all(w >= 0 for w in background) and mass > 0
    assert len(set(edges)) == len(edges) and all(0 <= i < j < n for i, j in edges)
    assert not any((u, v) in edges for u, v in combinations(sorted(terminals), 2))
    assert not any({(i,j), (i,k), (j,k)} <= set(edges) for i,j,k in combinations(range(n), 3))
    endpoint = []
    density = []
    for t in terminals:
        w = list(background)
        w[t] = mass
        e = [(u, v, w[u]*w[v]) for u,v in edges]
        density.append(F(2*sum(c for _, _, c in e), sum(w)**2))
        endpoint.append([sum(c for u,v,c in e if ((mask >> u ^ mask >> v) & 1) == 0)
                         for mask in range(1 << (n-1))])
    return list(zip(*endpoint)), density


def undominated(rows):
    # Replacing a dominated cut by a coordinatewise cheaper cut always helps a mixture.
    rows = set(rows)
    return tuple(sorted(q for q in rows if not any(
        r != q and all(a <= b for a,b in zip(r,q)) for r in rows)))


def best_pair(rows):
    # A convex piecewise affine maximum attains its segment minimum at an
    # endpoint or at a crossing of its coordinate cost functions.
    value = None
    for a in rows:
        for b in rows:
            terms = [(u-v,v) for u,v in zip(a,b)]
            candidates = {F(0), F(1)}
            for (g,d), (h,e) in combinations(terms, 2):
                if g != h:
                    candidates.add(F(e-d, g-h))
            for t in candidates:
                if 0 <= t <= 1:
                    loss = max(t*g+d for g,d in terms)
                    value = loss if value is None else min(loss,value)
    return value


def weighted(row, mix):
    return sum(x*y for x,y in zip(row,mix))


def on_facet(row, i, j, rows):
    # Every inequality must hold on the same closed subinterval.
    lo, hi = F(0), F(1)
    for other in rows:
        initial = row[j] - other[j]
        slope = row[i] - other[i] - initial
        if slope > 0:
            hi = min(hi,F(-initial,slope))
        elif slope < 0:
            lo = max(lo,F(-initial,slope))
        elif initial > 0:
            return False
    return lo <= hi


def facet_optima(rows):
    return tuple(q for q in sorted(set(rows)) if any(
        on_facet(q,i,j,rows) for i,j in combinations(range(3),2)))


def main():
    edges = [(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),
             (2,5),(2,6),(2,7),(3,6),(3,7),(4,7)]
    terminals = (0,6,7)
    background = (0,7,6,1,7,1,0,0)
    rows, density = endpoint_rows(8,edges,terminals,background,15)
    assert density == [F(394,1369),F(544,1369),F(544,1369)]
    front = undominated(rows)
    assert len(rows) == 128 and len(front) == 6
    budget = F(37**2,25)
    assert min(max(q) for q in rows) == 62
    assert best_pair(front) == F(384,7) > budget
    assert rows[120] == (0,15,90) and rows[30] == (64,49,49)
    assert max(weighted(q,(F(1,7),F(6,7))) for q in zip(rows[120],rows[30])) == F(384,7)
    # Three actual masks, with equal probabilities, satisfy all endpoint budgets.
    assert [rows[i] for i in (60,15,30)] == [(6,111,6),(15,0,105),(64,49,49)]
    avg = tuple(F(sum(q),3) for q in zip(rows[60],rows[15],rows[30]))
    assert avg == (F(85,3),F(160,3),F(160,3)) and max(avg) < budget
    # Pairwise compatibility already holds for each pair of endpoints.
    for i,j in combinations(range(3),2):
        assert best_pair(tuple((q[i],q[j]) for q in front)) <= budget
    # An actual interior split has all masses strictly positive and lies in the middle band.
    split = (F(4,5),F(1,10),F(1,10))
    assert weighted(density,split) == F(424,1369)
    assert F(2486,10000) < weighted(density,split) < F(3197,10000)
    assert min(weighted(q,split) for q in rows) == F(21,2)
    print(f"Eight vertices, endpoint budget {budget}, best single 62, best pair 384/7, "
          "three-cut average (85/3,160/3,160/3), middle split density 424/1369.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
