"""Exact coupling certificates for cuts on two vertex-disjoint pentagons."""

from itertools import permutations, product

ORDER = 5
ALL = (1 << ORDER) - 1


def rotate(mask, step):
    return ((mask << step) | (mask >> (ORDER - step))) & ALL


INDEPENDENT = tuple(mask for mask in range(ALL + 1) if not mask & rotate(mask, 1))
CUTS = tuple(rotate(0b01010, shift) for shift in range(ORDER))
DIHEDRAL = tuple(
    tuple((start + sign * i) % ORDER for i in range(ORDER))
    for start in range(ORDER)
    for sign in (1, -1)
)


def legal_matrices():
    return {
        rows for rows in product(INDEPENDENT, repeat=ORDER)
        if all(rows[i] & rows[i - 1] == 0 for i in range(ORDER))
    }


def maximal(rows, legal):
    for i, mask in enumerate(rows):
        for j in range(ORDER):
            if mask & (1 << j):
                continue
            extension = rows[:i] + (mask | (1 << j),) + rows[i + 1:]
            if extension in legal:
                return False
    return True


def orbit(rows):
    copies = set()
    for columns in DIHEDRAL:
        permuted = [
            sum(((row >> j) & 1) << columns[j] for j in range(ORDER))
            for row in rows
        ]
        for indices in DIHEDRAL:
            copies.add(tuple(permuted[i] for i in indices))
    return copies


def joining_loss(rows, left, right):
    return sum(
        (row & (right if (left >> i) & 1 else ALL ^ right)).bit_count()
        for i, row in enumerate(rows)
    )


def coupling(rows):
    losses = [
        [min(joining_loss(rows, left, right), joining_loss(rows, left, ALL ^ right))
         for right in CUTS]
        for left in CUTS
    ]
    total, permutation = min(
        (sum(losses[i][p[i]] for i in range(ORDER)), p)
        for p in permutations(range(ORDER))
    )
    # Replay the chosen signed cuts by visiting the joining edges individually.
    replay = 0
    for i, j in enumerate(permutation):
        left, right = CUTS[i], CUTS[j]
        if joining_loss(rows, left, ALL ^ right) < joining_loss(rows, left, right):
            right ^= ALL
        replay += sum(
            ((left >> u) & 1) == ((right >> v) & 1)
            for u in range(ORDER) for v in range(ORDER) if (rows[u] >> v) & 1
        )
    assert replay == total
    return total, max(min(row) for row in losses)


def edgewise_coupling(rows):
    """Find a signed permutation for which the five lost-edge sets are disjoint."""
    def lost_edges(left, right):
        return sum(
            1 << (ORDER * u + v)
            for u in range(ORDER) for v in range(ORDER)
            if rows[u] >> v & 1 and (left >> u & 1) == (right >> v & 1)
        )

    def extend(sample, used_states, already_lost):
        if sample == ORDER:
            return ()
        for j, child in enumerate(CUTS):
            if j in used_states:
                continue
            for sign in (0, ALL):
                edges = lost_edges(CUTS[sample], child ^ sign)
                if edges & already_lost:
                    continue
                tail = extend(sample + 1, used_states | {j}, already_lost | edges)
                if tail is not None:
                    return ((j, sign),) + tail
        return None

    witness = extend(0, set(), 0)
    assert witness is not None and len({j for j, _ in witness}) == ORDER
    for u in range(ORDER):
        for v in range(ORDER):
            if rows[u] >> v & 1:
                loss = sum(
                    (CUTS[i] >> u & 1) == ((CUTS[j] ^ sign) >> v & 1)
                    for i, (j, sign) in enumerate(witness)
                )
                assert loss <= 1
    return witness


def main():
    legal = legal_matrices()
    maximal_matrices = {rows for rows in legal if maximal(rows, legal)}
    assert len(legal) == 25531 and len(maximal_matrices) == 220
    remaining = maximal_matrices.copy()
    print("rows, orbit size, joining edges, minimum five-cut total, worst preset parent, edgewise witness")
    while remaining:
        rows = min(remaining)
        copies = orbit(rows)
        assert copies <= remaining
        remaining -= copies
        total, preset = coupling(rows)
        assert total <= 10
        witness = tuple((j, bool(sign)) for j, sign in edgewise_coupling(rows))
        print(rows, len(copies), sum(row.bit_count() for row in rows), total, preset, witness)
    print("Verified all 25,531 labelled patterns via 220 maximal extensions.")


if __name__ == "__main__":
    main()
