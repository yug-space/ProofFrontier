"""Find and replay optimal fractional cut covers for the five-vertex separator templates."""
import argparse
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import gcd, lcm
from pathlib import Path

BASE_PAIRS = tuple((i, j) for j in range(5) for i in range(j))
PERMUTATIONS = tuple(permutations(range(5)))
CERTIFICATES = Path(__file__).with_suffix(".json")


def permute(mask, perm):
    return sum(1 << perm[i] for i in range(5) if mask >> i & 1)


def base_mask(edges):
    return sum(1 << i for i, edge in enumerate(BASE_PAIRS) if edge in edges)


def conjugate(edges, perm):
    return {tuple(sorted((perm[i], perm[j]))) for i, j in edges}


def bases():
    seen = set()
    for mask in range(1 << len(BASE_PAIRS)):
        if mask in seen:
            continue
        edges = {e for i, e in enumerate(BASE_PAIRS) if mask >> i & 1}
        if any(all(e in edges for e in combinations(triple, 2)) for triple in combinations(range(5), 3)):
            continue
        seen.update(base_mask(conjugate(edges, p)) for p in PERMUTATIONS)
        yield mask, edges


class Template:
    def __init__(self, base):
        nodes = [1 << i for i in range(5)]
        independent = [s for s in range(1, 32) if s.bit_count() >= 2
                       and all(s & (1 << u) == 0 or s & (1 << v) == 0 for u, v in base)]
        nodes += sorted(independent, key=lambda s: (s.bit_count(), s))
        self.nodes = nodes
        self.core = sum(s.bit_count() <= 2 for s in nodes)
        self.edges = [(i, j) for i, j in combinations(range(len(nodes)), 2)
                      if ((i, j) in base if j < 5 else
                          bool(nodes[i] & nodes[j]) if i < 5 else nodes[i] & nodes[j] == 0)]
        self.automorphisms = [[nodes.index(permute(s, p)) for s in nodes]
                              for p in PERMUTATIONS if conjugate(base, p) == base]
        index = {edge: i for i, edge in enumerate(self.edges)}
        self.orbits = []
        self.edge_orbit = [-1] * len(index)
        for i, (u, v) in enumerate(self.edges):
            if self.edge_orbit[i] >= 0:
                continue
            orbit = sorted({index[tuple(sorted((p[u], p[v])))] for p in self.automorphisms})
            for j in orbit:
                self.edge_orbit[j] = len(self.orbits)
            self.orbits.append(orbit)
        self.internal = []
        self.external = [[] for _ in nodes[self.core:]]
        for i, (u, v) in enumerate(self.edges):
            if v < self.core:
                self.internal.append((i, u, v))
            else:
                assert u < self.core
                self.external[v-self.core].append((i, u))

    def loss_counts(self, mask):
        counts = [0] * len(self.orbits)
        for n, (i, j) in enumerate(self.edges):
            if (mask >> i ^ mask >> j) & 1 == 0:
                counts[self.edge_orbit[n]] += 1
        return counts

    def check_dual(self, weights):
        """Exact minimum cost by optimizing the independent large-pattern vertices separately."""
        edge_weights = [weights[k] for k in self.edge_orbit]
        best = sum(edge_weights)
        for cut in range(0, 1 << self.core, 2):
            cost = sum(edge_weights[i] for i, u, v in self.internal if (cut >> u ^ cut >> v) & 1 == 0)
            for neighbors in self.external:
                ones = sum(edge_weights[i] for i, u in neighbors if cut >> u & 1)
                cost += min(ones, sum(edge_weights[i] for i, _ in neighbors)-ones)
            best = min(best, cost)
        return Fraction(best, sum(edge_weights))


def integer_vector(values):
    scale = lcm(*(x.denominator for x in values))
    vector = [int(v * scale) for v in values]
    d = gcd(*vector)
    return [v // d for v in vector]


def compact_cover(tpl, record):
    """Turn orbit averages into an ordinary cut mix, then sparsify at the quarter threshold."""
    import numpy as np
    from scipy.optimize import linprog

    pool = {}
    for c, k in record["cuts"]:
        for perm in tpl.automorphisms:
            image = sum(((c >> i) & 1) << j for i, j in enumerate(perm))
            pool[image] = pool.get(image, 0) + k
    masks = list(pool)
    matrix = np.array([[(c >> i ^ c >> j) & 1 == 0 for c in masks] for i,j in tpl.edges],dtype=float)
    result = linprog(np.linspace(0, 1, len(masks)), A_ub=matrix, b_ub=np.full(len(tpl.edges),.25),
                     A_eq=[np.ones(len(masks))], b_eq=[1], bounds=(0,None), method="highs")
    assert result.success
    numbers = [Fraction(float(v)).limit_denominator(10**7) for v in result.x]
    if sum(numbers) == 1:
        compact = [(m, k) for m,k in zip(masks,integer_vector(numbers)) if k]
        if all(4*sum(k for c,k in compact if (c>>i ^ c>>j)&1==0) <= sum(k for _,k in compact)
               for i,j in tpl.edges):
            if len(compact) < len(pool):
                pool = dict(compact)
    vertex = [i if i < 5 else 5+s for i, s in enumerate(tpl.nodes)]
    return [[sum(((cut >> i) & 1) << v for i, v in enumerate(vertex)), k]
            for cut, k in pool.items()]


def solve(tpl):
    import numpy as np
    from scipy.optimize import linprog

    masks = np.arange(0, 1 << tpl.core, 2, dtype=np.int64)
    colors = (masks[:, None] >> np.arange(tpl.core) & 1).astype(np.uint8)
    u = np.array([u for _, u, _ in tpl.internal])
    v = np.array([v for _, _, v in tpl.internal])
    internal = (colors[:, u] == colors[:, v]).astype(float)
    indices = [i for i, _, _ in tpl.internal]
    sets = [(np.array([i for i, _ in block]), colors[:, [u for _, u in block]].astype(float))
            for block in tpl.external]
    sizes = np.array(list(map(len, tpl.orbits)))
    n = len(sizes)

    def price(w):
        edge_weights = (w/sizes)[tpl.edge_orbit]
        cost = internal @ edge_weights[indices]
        bits = []
        for idx, local in sets:
            positive = local @ edge_weights[idx]
            negative = edge_weights[idx].sum()-positive
            bits.append(positive < negative)
            cost += np.minimum(positive, negative)
        pick = int(np.argmin(cost))
        mask = int(masks[pick])
        mask += sum(int(v[pick]) << (tpl.core+j) for j, v in enumerate(bits))
        return mask, cost[pick]

    rng = np.random.default_rng(2305)
    active = dict.fromkeys(price(w)[0] for w in rng.dirichlet(np.ones(n), size=100))
    for _ in range(2000):
        cuts = list(active)
        A = np.array([tpl.loss_counts(c) for c in cuts])/sizes
        result = linprog(np.r_[np.zeros(n), -1], A_ub=np.c_[-A, np.ones(len(A))],
                         b_ub=np.zeros(len(A)), A_eq=[np.r_[np.ones(n), 0]], b_eq=[1],
                         bounds=(0,None), method="highs")
        assert result.success
        cut, low = price(result.x[:-1])
        if result.x[-1]-low < 1e-8:
            break
        assert cut not in active
        active[cut] = None
    else:
        raise RuntimeError("column generation did not converge")
    rational = lambda v: Fraction(float(v)).limit_denominator(100000)
    primal = [rational(-x) for x in result.ineqlin.marginals]
    dual = [rational(v)/int(s) for v, s in zip(result.x, sizes)]
    out = {"rate": str(rational(result.x[-1])),
           "cuts": [[int(c), k] for c, k in zip(cuts, integer_vector(primal)) if k],
           "dual": integer_vector(dual)}
    out["cover"] = compact_cover(tpl, out)
    return out


def check(tpl, record):
    rate = Fraction(record["rate"])
    assert all(isinstance(c, int) and 0 <= c < 1 << len(tpl.nodes)
               and isinstance(k, int) and k > 0 for c, k in record["cuts"])
    total = sum(k for _, k in record["cuts"])
    loads = [0] * len(tpl.orbits)
    for c, k in record["cuts"]:
        for i, count in enumerate(tpl.loss_counts(c)):
            loads[i] += count * k
    assert max(Fraction(a, total*len(o)) for a,o in zip(loads,tpl.orbits)) == rate
    dual = record["dual"]
    assert len(dual) == len(tpl.orbits) and all(isinstance(z, int) and z >= 0 for z in dual)
    assert tpl.check_dual(dual) == rate
    canon = [i if i<5 else 5+s for i,s in enumerate(tpl.nodes)]
    flat = record["cover"]
    assert all(isinstance(c,int) and 0<=c<1<<37 and isinstance(k,int) and k>0 for c,k in flat)
    assert all(4*sum(k for c,k in flat if (c>>canon[i] ^ c>>canon[j])&1==0) <= sum(k for _,k in flat)
               for i,j in tpl.edges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="requires NumPy and SciPy")
    args = parser.parse_args()
    records = {} if args.generate else json.loads(CERTIFICATES.read_text())
    rows = list(bases())
    assert len(rows) == 14
    for mask, base in rows:
        tpl = Template(base)
        if args.generate:
            records[str(mask)] = solve(tpl)
        record = records[str(mask)]
        check(tpl, record)
        print(mask, len(base), len(tpl.nodes), len(tpl.edges), record["rate"], flush=True)
    assert set(records) == {str(m) for m, _ in rows}
    if args.generate:
        CERTIFICATES.write_text(json.dumps(records,indent=1)+"\n")


if __name__ == "__main__":
    main()
