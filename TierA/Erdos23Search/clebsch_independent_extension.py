"""Exact two-orbit cut certificate for the Clebsch graph with independent extensions."""
from fractions import Fraction
from itertools import combinations, permutations, product


def clebsch_extension():
    even = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
    vertices = range(len(even))
    edges = [(i, j) for i, j in combinations(vertices, 2)
             if (even[i] ^ even[j]).bit_count() == 4]
    adjacent = [sum(1 << j for j in vertices if (even[i] ^ even[j]).bit_count() == 4)
                for i in vertices]
    maximal = []
    for group in range(1, 1 << 16):
        if any(adjacent[i] & group for i in vertices if group >> i & 1):
            continue
        if all(group >> i & 1 or adjacent[i] & group for i in vertices):
            maximal.append(group)
    tetra = sorted(set(maximal) - set(adjacent))
    assert len(edges) == 40 and len(maximal) == 56 and len(tetra) == 40
    assert all(group.bit_count() == 4 for group in tetra)
    return even, edges, tetra


def verify_transitivity(even, edges, tetra):
    """An even translation and a coordinate permutation preserve distance four."""
    spoke = (tetra[0], next(i for i in range(16) if tetra[0] >> i & 1))
    core_orbit, spoke_orbit = set(), set()
    for perm, delta in product(permutations(range(5)), even):
        action = [even.index(delta ^ sum(((x >> k) & 1) << perm[k] for k in range(5)))
                  for x in even]
        core_orbit.add(tuple(sorted(action[i] for i in edges[0])))
        image_tetra = sum(1 << action[i] for i in range(16) if spoke[0] >> i & 1)
        spoke_orbit.add((image_tetra, action[spoke[1]]))
    assert core_orbit == set(edges)
    assert spoke_orbit == {(group, i) for group in tetra for i in range(16) if group >> i & 1}


def main():
    even, edges, tetra = clebsch_extension()
    verify_transitivity(even, edges, tetra)

    def losses(mask):
        core = sum((mask >> i ^ mask >> j) & 1 == 0 for i, j in edges)
        # The new vertices are independent, so each chooses its colour optimally.
        spokes = sum(min(k, 4 - k) for group in tetra for k in [(group & mask).bit_count()])
        return core, spokes

    assert losses(255) == (8, 48) and losses(279) == (15, 30)
    mixing = Fraction(15, 23)
    for i, size in enumerate((40, 160)):
        loss = (mixing * losses(255)[i] + (1 - mixing) * losses(279)[i]) / size
        assert loss == Fraction(6, 23)
    # Every core cut extends to a full cut achieving its optimal spoke count.
    # The fixed last colour accounts for complementation.
    dual = min(18 * a + 7 * b for mask in range(1 << 15) for a, b in [losses(mask)])
    assert dual == 480 and Fraction(dual, 18 * 40 + 7 * 160) == Fraction(6, 23)
    print("56 vertices, 40 core edges and 160 spokes. Exact per-edge cut loss 6/23.")
    print("Every graph mapping here satisfies the conjecture for 2m/n² ≤ 23/75.")


if __name__ == "__main__":
    main()
