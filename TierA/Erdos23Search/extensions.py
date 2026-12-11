"""Replay the exhaustive two-vertex extension check for McKay's six order-23 cores."""

import argparse
import hashlib
from collections.abc import Iterator
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

N = 23
FULL = (1 << N) - 1
INPUT_SHA256 = "2669d02b2a83838913d00dd2b2c76d3d7c49929f3b7f0d39f32b32ea58b9bd96"
# Each row contains its exact maximum, one extension attaining it, and a palette
# of old-core cuts. For each cut the verifier tries all four new colors.
RECORDS = [
    (24, (2046, 30845, 0), [493462, 2047]),
    (23, (3935, 28863, 0), [102239, 2126015, 4095]),
    (22, (26175, 6623, 0), [498112, 7167, 6623, 8191, 26175, 104927]),
    (21, (197312, 303360, 1),
     [500672, 16383, 24575, 500703, 9183, 23615, 500673, 500678, 500696, 500674, 500675, 500676, 500677]),
    (25, (2015, 30783, 0), [2015, 30783]),
    (21, (30734, 1072, 1),
     [32767, 523326, 32705, 31806, 31807, 31998, 32574, 31870, 31871, 31934, 31935, 1015870]),
]
UNIFORM_CUTS = [(2047, 30845), (28927, 3935), (6655, 26175),
                (9215, 23615), (2015, 30783), (31807, 32705)]


def bits(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def edge_pairs(n: int):
    return ((i, j) for j in range(n) for i in range(j))


def decode(row: str) -> list[int]:
    assert ord(row[0]) - 63 == N
    raw = ''.join(f'{ord(c) - 63:06b}' for c in row[1:])
    adj = [0] * N
    for (i, j), present in zip(edge_pairs(N), raw):
        if present == '1':
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return adj


def encode(adj: list[int]) -> str:
    raw = ''.join(str(adj[i] >> j & 1) for i, j in edge_pairs(len(adj)))
    raw += '0' * (-len(raw) % 6)
    return chr(63 + len(adj)) + ''.join(chr(63 + int(raw[i:i + 6], 2))
                                        for i in range(0, len(raw), 6))


def maximal_cliques(adj: list[int]) -> Iterator[int]:
    """Bron-Kerbosch with a pivot. Bit i records membership of vertex i."""
    def visit(chosen: int, candidates: int, excluded: int):
        if not candidates and not excluded:
            yield chosen
            return
        pivot = max(bits(candidates | excluded), key=lambda i: (adj[i] & candidates).bit_count())
        for v in bits(candidates & ~adj[pivot]):
            yield from visit(chosen | (1 << v), candidates & adj[v], excluded & adj[v])
            candidates ^= 1 << v
            excluded |= 1 << v

    yield from visit(0, (1 << len(adj)) - 1, 0)


def maximal_pairs(adj: list[int], linked: int) -> set[tuple[int, int]]:
    # A clique in the two-layer compatibility graph is a pair of independent
    # neighborhoods. When linked, the same vertex cannot occur in both layers.
    compatibility = []
    for v in range(2 * N):
        layer, i = divmod(v, N)
        same = FULL ^ (adj[i] | (1 << i))
        across = (FULL ^ (1 << i)) if linked else FULL
        compatibility.append((same << (N * layer)) | (across << (N * (1 - layer))))
    return {tuple(sorted((m & FULL, m >> N))) for m in maximal_cliques(compatibility)}


def count_pairs(adj: list[int]) -> tuple[int, int]:
    @cache
    def disjoint_assignments(available: int, used_a: int) -> int:
        # Choose A by branching. At a leaf count all available independent B.
        if not available:
            return independent_count(FULL ^ used_a)
        bit = available & -available
        v = bit.bit_length() - 1
        return (disjoint_assignments(available ^ bit, used_a)
                + disjoint_assignments((available ^ bit) & ~adj[v], used_a | bit))

    @cache
    def independent_count(available: int) -> int:
        if not available:
            return 1
        bit = available & -available
        v = bit.bit_length() - 1
        return independent_count(available ^ bit) + independent_count((available ^ bit) & ~adj[v])

    nind = independent_count(FULL)
    # Only the empty pair is both disjoint and fixed under swapping the vertices.
    disjoint = (disjoint_assignments(FULL, 0) + 1) // 2
    return nind * (nind + 1) // 2, disjoint


def core_cost(adj: list[int], cut: int) -> int:
    return sum(1 for i, j in edge_pairs(N) if adj[i] >> j & 1 and (cut >> i ^ cut >> j) & 1 == 0)


def new_cost(cut: int, a: int, b: int, linked: int) -> int:
    a1 = (cut & a).bit_count()
    b1 = (cut & b).bit_count()
    a0 = a.bit_count() - a1
    b0 = b.bit_count() - b1
    return min(a1 + b1 + linked, a1 + b0, a0 + b1, a0 + b0 + linked)


def extend(core: list[int], a: int, b: int, link: int) -> list[int]:
    adj = core + [a | (link << 24), b | (link << 23)]
    for v in bits(a):
        adj[v] |= 1 << 23
    for v in bits(b):
        adj[v] |= 1 << 24
    return adj


def prove_lower_bound(adj: list[int], threshold: int) -> None:
    """Rule out any cheaper cut by exact binary branching with a lower bound."""
    assert all(not (adj[i] & adj[j]) for i, j in edge_pairs(25) if adj[i] >> j & 1)

    def visit(left: int, right: int, free: int, paid: int) -> None:
        if paid >= threshold:
            return
        if not free:
            raise ValueError(f'cheaper cut {left}, cost {paid}')
        counts = [((adj[v] & left).bit_count(), (adj[v] & right).bit_count(), v) for v in bits(free)]
        if paid + sum(min(x, y) for x, y, _ in counts) >= threshold:
            return
        x, y, v = max(counts, key=lambda t: t[0] + t[1])
        bit = 1 << v
        visit(left | bit, right, free ^ bit, paid + x)
        visit(left, right | bit, free ^ bit, paid + y)

    visit(1, 0, (1 << 25) - 2, 0)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='?', type=Path, default=Path(__file__).with_name('minbip23_20x.g6'))
    args = parser.parse_args()
    if not __debug__:
        parser.error('run without -O so verification assertions are enabled')
    contents = args.inputs.read_bytes()
    assert hashlib.sha256(contents).hexdigest() == INPUT_SHA256
    rows = contents.decode('ascii').splitlines()
    assert len(rows) == len(RECORDS)
    total = total_maximal = 0
    for index, (row, (target, witness, palette), two) in enumerate(zip(rows, RECORDS, UNIFORM_CUTS), 1):
        adj = decode(row)
        assert encode(adj) == row
        costs = {cut: core_cost(adj, cut) for cut in set(palette) | set(two)}
        counts = count_pairs(adj)
        maxima = []
        for linked in (0, 1):
            pairs = maximal_pairs(adj, linked)
            maxima.append(len(pairs))
            for a, b in pairs:
                assert any(costs[c] + new_cost(c, a, b, linked) <= target for c in palette)
        # The two-mask certificate also works for overlapping maximal neighborhoods
        # even with the new edge present. These supersets cover every legal pair.
        independent = sorted(maximal_cliques([FULL ^ (adj[i] | (1 << i)) for i in range(N)]))
        for a, b in combinations_with_replacement(independent, 2):
            assert any(costs[c] + new_cost(c, a, b, 1) <= 25 for c in two)
        a, b, linked = witness
        graph = extend(adj, a, b, linked)
        assert min(costs[c] + new_cost(c, a, b, linked) for c in palette) == target
        prove_lower_bound(graph, target)
        print(f'row {index}  pairs {counts}  maximal {tuple(maxima)}  maximum {target}  witness {encode(graph)}')
        total += sum(counts)
        total_maximal += sum(maxima)
    print(f'verified {total:,} two-vertex extensions through {total_maximal:,} maximal pairs')


if __name__ == '__main__':
    main()
