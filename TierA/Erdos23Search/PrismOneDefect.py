"""Certify the optimum from atomic homomorphisms at the minimum possible defect."""

from math import isqrt


def atomic_assignment(weights, edges, merged, mass):
    """Homomorphism to the two-shore four-label prism after contracting a failed edge."""
    first, second = merged
    vertices = [i for i, w in enumerate(weights) if w and i != second]
    ids = {u: i for i, u in enumerate(vertices)}
    ids[second] = ids[first]
    neighbors = [set() for _ in vertices]
    for u, v in edges:
        if weights[u] and weights[v] and ids[u] != ids[v]:
            neighbors[ids[u]].add(ids[v])
            neighbors[ids[v]].add(ids[u])
    sizes = [weights[u] + (weights[second] if u == first else 0) for u in vertices]
    order = sorted(range(len(sizes)), key=lambda j: (-len(neighbors[j]), j))

    # State 4s+c encodes a shore and label. For each domain bitset precompute the
    # union of all states its neighbor can take while satisfying the constraint.
    adjacent = [
        sum(1 << j for j in range(8) if (i // 4 == j // 4) != (i % 4 == j % 4))
        for i in range(8)
    ]
    compatible = [0] * 256
    for mask in range(1, 256):
        bit = mask & -mask
        compatible[mask] = compatible[mask - bit] | adjacent[bit.bit_length() - 1]
    total = sum(weights)
    targets = (mass, total - mass)

    def extend(domains, queue):
        for i in queue:
            permitted = compatible[domains[i]]
            for j in neighbors[i]:
                reduced = domains[j] & permitted
                if not reduced:
                    return None
                if reduced != domains[j]:
                    domains[j] = reduced
                    queue.append(j)
        low = sum(w for w, mask in zip(sizes, domains) if mask & 240 == 0)
        high = sum(w for w, mask in zip(sizes, domains) if mask & 15)
        if not any(low <= m <= high for m in targets):
            return None
        pending = [i for i in order if domains[i].bit_count() > 1]
        if not pending:
            return domains
        i = min(pending, key=lambda i: domains[i].bit_count())
        mask = domains[i]
        while mask:
            bit = mask & -mask
            mask -= bit
            branch = domains.copy()
            branch[i] = bit
            answer = extend(branch, [i])
            if answer is not None:
                return answer
        return None

    # Swapping shores and permuting labels makes state 0 a valid anchor.
    domains = [255] * len(vertices)
    domains[order[0]] = 1
    found = extend(domains, [order[0]])
    if found is None:
        return None
    states = [found[ids[u]].bit_length() - 1 if w else 0 for u, w in enumerate(weights)]
    left_mass = sum(w for s, w in zip(states, weights) if s < 4)
    if left_mass != mass:
        states = [s ^ 4 for s in states]
    x = tuple(4 * w if s < 4 else 0 for s, w in zip(states, weights))
    labels = tuple(s % 4 for s in states)
    assert sum(x) == 4 * mass
    return x, labels + labels


def one_defect_optimum(weights, edges, lower_q4):
    """Return an exact optimum when one lightest edge fails and discrete gaps certify it."""
    light = [(u, v) for u, v in edges if 4 * weights[u] * weights[v] == lower_q4]
    if not lower_q4 or not light:
        return None
    # If any edge is even lighter, two or more failed edges could attain this floor.
    if any(0 < 4 * weights[u] * weights[v] < lower_q4 for u, v in edges):
        return None
    total = sum(weights)
    cache = {}
    tests = 0

    def atomic(mass):
        nonlocal tests
        mass = min(mass, total - mass)
        if mass not in cache:
            cache[mass] = None
            for edge in light:
                tests += 1
                result = atomic_assignment(weights, edges, edge, mass)
                if result is not None:
                    cache[mass] = result
                    break
        return cache[mass]

    # A quarter-unit increase in defect costs 50 integer score units. A witness
    # with gap squared at most 50 therefore excludes every larger defect.
    mass = total // 2
    while mass >= 0 and 2 * total - 4 * mass <= isqrt(50):
        witness = atomic(mass)
        if witness is not None:
            gap = 2 * total - 4 * mass
            if gap:
                # At the defect floor, both endpoints of an interior affine
                # segment attain that same floor. Only a segment straddling
                # the exact half could beat the closest feasible atomic shore.
                for size in set(weights) - {0}:
                    for a in range(max(0, (total - 2 * size) // 2 + 1), total // 2 + 1):
                        if (
                            2 * a < total < 2 * (a + size)
                            and a + size <= total
                            and atomic(a) is not None
                            and atomic(a + size) is not None
                        ):
                            return None
            return 50 * lower_q4 + gap**2, witness, tests
        mass -= 1
    return None
