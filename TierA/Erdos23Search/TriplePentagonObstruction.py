"""Verify three triple-pentagon obstructions using only integer arithmetic."""

from fractions import Fraction
from itertools import permutations, product

from PentagonPairCoupling import legal_matrices, maximal

GENERATORS = (1, 2, 4, 8, 15)
ALT = tuple(sum(((10 >> ((i - j) % 5)) & 1) << i for i in range(5)) for j in range(5))
ALL_PAIRS = ((0, 1), (0, 2), (1, 2))


def cycle_images():
    result = []
    for order in permutations(GENERATORS):
        for start in range(16):
            point = start
            image = []
            for step in order:
                image.append(point)
                point ^= step
            assert point == start and len(set(image)) == 5
            result.append(tuple(image))
    assert len(set(result)) == len(result) == 1920
    return result


def fits(left, right, join):
    return all(left[u] ^ right[v] in GENERATORS for u, v in join)


def entries(rows):
    return [(i, j) for i, row in enumerate(rows) for j in range(5) if row >> j & 1]


def graph(joins):
    edges = {
        tuple(sorted((5 * t + i, 5 * t + (i + 1) % 5)))
        for t in range(3)
        for i in range(5)
    }
    for (a, b), join in zip(ALL_PAIRS, joins, strict=True):
        edges.update((5 * a + i, 5 * b + j) for i, j in entries(join))
    adj = [set() for _ in range(15)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(not adj[u] & adj[v] for u, v in edges)
    return sorted(edges)


def transpose(rows):
    return tuple(
        sum(1 << i for i, row in enumerate(rows) if row >> j & 1) for j in range(5)
    )


def finite_hom_checks(images, joins, compatible):
    a01, a02, a12 = map(entries, joins)
    first = images[0]
    choices1 = [r for r in images if fits(first, r, a01)]
    choices2 = [r for r in images if fits(first, r, a02)]
    assert (len(choices1), len(choices2)) == compatible
    assert not any(fits(a, b, a12) for a, b in product(choices1, choices2))


R = (0, 5, 10, 5, 10)
# Vertices occur in ascending order inside each edge, and the edge list is
# lexicographically sorted. Cut masks use bit v for vertex v.
# fmt: off
CASES = [
    {
        "name": '36-edge example',
        "joins": [(18, 5, 10, 1, 8), (10, 16, 8, 1, 20), (4, 16, 5, 2, 1)],
        "minimum": 6, "unrestricted": Fraction(3,13), "compatible": (2,2),
        "dual": [
            1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0,
            1, 1, 1, 1, 1, 2, 1, 1, 1,
        ],
        "primal": [
            (11382, 1), (5451, 1), (11956, 1), (9649, 1), (11634, 1), (10970, 3), (1205, 1),
            (13643, 1), (14154, 1), (9586, 1), (5718, 1),
        ],
        "restricted": Fraction(9, 35),
        "marginal_primal": [
            (27306, 1), (26986, 1), (27338, 1), (23370, 2), (14154, 2), (19124, 3),
            (27316, 2), (11444, 2), (20809, 1), (20905, 1), (9641, 2), (18857, 1),
            (27049, 2), (11634, 3), (9586, 3), (14162, 1), (21797, 6), (21925, 1),
        ],
        "edge_prices": [
            0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
            1, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        "tile_prices": [(2, 2, 2, 1, 1), (0, 0, 0, 0, 0), (0, 0, 1, 0, 0)],
        "alternating": Fraction(1, 4),
        "alternating_dual": [
            0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 1, 0, 0,
            0, 0, 1, 1, 0, 0, 0, 0, 0,
        ],
        "alternating_primal": [
            (23370, 2), (14154, 2), (10932, 1), (11956, 1), (19124, 2), (23252, 1),
            (11444, 1), (20777, 1), (27049, 1), (13650, 1), (11634, 3), (9586, 1),
            (14162, 1), (5445, 1), (21797, 4), (21925, 1),
        ],
    },
    {
        "name": 'cyclic 39-edge example',
        "joins": [R, transpose(R), R],
        "minimum": 3, "unrestricted": Fraction(3,13), "compatible": (2,2),
        "dual": [
            1, 2, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0,
            0, 0, 1, 1, 1, 1, 2, 1, 2, 0, 0, 2,
        ],
        "primal": [
            (11318, 1), (5835, 1), (13850, 1), (9517, 2), (9882, 1), (13737, 1), (13494, 1),
            (10570, 9), (11866, 3), (11578, 2), (10059, 3), (15540, 1), (11570, 1),
            (5782, 3), (13492, 2), (5773, 3), (13982, 1), (1615, 2), (11322, 1),
        ],
        "restricted": Fraction(4, 15),
        "marginal_primal": [
            (10570, 12), (26996, 1), (22964, 3), (11444, 1), (22708, 3), (13492, 3),
            (26804, 1), (18793, 3), (26985, 3), (9641, 3), (19273, 3), (26994, 3),
            (11570, 3), (19154, 3), (26930, 3), (20837, 1), (26981, 1), (21189, 3),
            (20901, 3), (22949, 3), (21317, 1),
        ],
        "edge_prices": [
            0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0,
        ],
        "tile_prices": [(1, 2, 2, 2, 2), (-1, 1, 1, 1, 0), (0, 1, 2, 2, 0)],
        "alternating": Fraction(5, 21),
        "alternating_dual": [
            2, 2, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 2, 0, 1, 1, 0,
            0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0,
        ],
        "alternating_primal": [
            (10570, 5), (22964, 1), (22708, 1), (13492, 2), (26804, 1), (26985, 2),
            (9513, 1), (26994, 2), (11442, 1), (18789, 1), (21189, 2), (20901, 2),
        ],
    },
    {
        "name": "35-edge alternating obstruction",
        "joins": [(20,0,5,8,2),(1,10,16,4,16),(9,2,4,9,20)],
        "minimum": 6, "unrestricted": Fraction(5,21), "compatible": (2,3),
        "dual": [1,1,0,1,1,0,0,1,1,1,0,0,1,1,1,1,1,1,0,1,1,0,0,0,0,0,1,0,1,0,1,0,1,1,1],
        "primal": [(5430,3),(11932,4),(9930,4),(10581,1),(5974,4),(13381,1),(11085,1),
                   (11962,1),(6578,1),(9805,2),(14645,2),(13910,3),(11924,4),(5818,1),
                   (2994,1),(13653,2),(13972,1),(10938,1),(11029,1),(11077,1),(11188,1),
                   (9914,1),(11853,1)],
        "restricted": Fraction(7,25),
        "marginal_primal": [(19114,1),(22218,1),(9930,2),(22090,1),(10900,1),(11924,2),
                            (13908,1),(11092,1),(27305,1),(18729,1),(26793,2),(27465,1),
                            (5426,1),(20914,1),(22962,1),(18866,1),(21682,1),(22853,2),
                            (13637,1),(20837,2)],
        "edge_prices": [0,0,0,0,0,0,1,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,1,0,1,1,0,0,0,0,0],
        "tile_prices": [(3,3,3,3,3),(0,0,0,0,0),(0,-1,-1,1,0)],
        "alternating": Fraction(5,19),
        "alternating_dual": [0,0,0,1,1,0,1,1,0,1,0,1,0,2,2,1,1,0,0,0,1,0,1,0,0,0,2,0,1,0,1,0,1,0,0],
        "alternating_primal": [(19114,2),(22218,2),(9930,1),(11924,3),(27337,1),(18857,1),
                               (26793,1),(5810,1),(20850,1),(22834,1),(21938,1),(22962,1),
                               (22853,2),(20837,1)],
    },
]
# fmt: on


def monochromatic(mask, edge):
    u, v = edge
    return 1 - ((mask >> u ^ mask >> v) & 1)


def loss(mask, edges, weights):
    return sum(w * monochromatic(mask, e) for e, w in zip(edges, weights, strict=True))


def fraction_bound(cuts, edges):
    assert all(0 <= mask < 1 << 15 and w > 0 for mask, w in cuts)
    mass = sum(w for _, w in cuts)
    return max(
        Fraction(sum(w * monochromatic(mask, e) for mask, w in cuts), mass)
        for e in edges
    )


def restricted_states():
    states = {}
    for tile_states in product(range(5), repeat=3):
        a, b, c = (ALT[i] for i in tile_states)
        for flip_b, flip_c in product((0, 31), repeat=2):
            mask = a | (b ^ flip_b) << 5 | (c ^ flip_c) << 10
            states[mask] = tile_states
    assert len(states) == 500
    return states


def verify(case, images, states):
    joins = case["joins"]
    edges = graph(joins)
    finite_hom_checks(images, joins, case["compatible"])
    dual = case["dual"]
    assert sum(dual) > 0 and min(dual) >= 0
    uniform, weighted = len(edges), sum(dual)
    for mask in range(1 << 14):
        uniform = min(uniform, sum(monochromatic(mask, e) for e in edges))
        weighted = min(weighted, loss(mask, edges, dual))
    assert uniform == case["minimum"]
    assert 25 * uniform < 15**2
    # 8*dual+1 is a strictly positive dual witnessing failure at 1/5.
    assert 5 * (8 * weighted + uniform) > 8 * sum(dual) + len(edges)
    q = fraction_bound(case["primal"], edges)
    assert (
        Fraction(weighted, sum(dual)) == q == case["unrestricted"] < Fraction(800, 3197)
    )
    alt_cuts = case["alternating_primal"]
    assert all(mask in states for mask, _ in alt_cuts)
    alt_prices = case["alternating_dual"]
    assert min(alt_prices) >= 0 and sum(alt_prices) > 0
    alt_min = min(loss(mask, edges, alt_prices) for mask in states)
    alt = fraction_bound(alt_cuts, edges)
    assert alt == Fraction(alt_min, sum(alt_prices)) == case["alternating"]
    assert q < alt
    cuts = case["marginal_primal"]
    mass = sum(w for _, w in cuts)
    assert all(mask in states for mask, _ in cuts)
    for t, j in product(range(3), range(5)):
        assert 5 * sum(w for mask, w in cuts if states[mask][t] == j) == mass
    upper = fraction_bound(cuts, edges)
    prices = case["edge_prices"]
    state_prices = case["tile_prices"]
    assert min(prices) >= 0 and sum(prices) > 0
    for mask, tile_states in states.items():
        rhs = sum(price[s] for price, s in zip(state_prices, tile_states, strict=True))
        assert loss(mask, edges, prices) >= rhs
    lower = Fraction(sum(map(sum, state_prices)), 5 * sum(prices))
    assert lower == upper == case["restricted"] > Fraction(800, 3197)
    print(
        f"{case['name']}: {len(edges)} edges, minimum {uniform}, fractional {q}, alternating {alt}, uniform tile marginals {upper}, Clebsch maps 0"
    )


def main():
    images = cycle_images()
    legal = legal_matrices()
    maximal_joins = [rows for rows in legal if maximal(rows, legal)]
    assert len(legal) == 25531 and len(maximal_joins) == 220
    for rows in maximal_joins:
        join = entries(rows)
        assert any(fits(images[0], other, join) for other in images)
    print("All 25,531 two-pentagon patterns map to Clebsch via 220 maximal joins.")
    states = restricted_states()
    for case in CASES:
        verify(case, images, states)


if __name__ == "__main__":
    main()
