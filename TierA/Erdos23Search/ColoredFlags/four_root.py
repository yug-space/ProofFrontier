"""Find and check a four-root switch on the exact diagonal witness."""

import json
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
from math import lcm

from clebsch_marginal import WITNESS, histogram
from paired_six import adjacency, colored_states, first, second


def main():
    graphs = [g for red, g in colored_states() if red == 0]
    keep = [i for i, x in enumerate(histogram(graphs)) if x]
    entries = [
        (k, Fraction(w))
        for k, w in json.loads(
            WITNESS.with_name("clebsch_diagonal_witness.json").read_text()
        )
    ]
    den = lcm(*(w.denominator for _, w in entries))
    blocks = defaultdict(lambda: defaultdict(int))
    for k, w in entries:
        g, pair = divmod(k, len(first))
        assert first[pair] == second[pair]
        color = int(first[pair]) * 2
        adj = adjacency(6, graphs[keep[g]])
        for r0, r1, r2, r3, u, v in permutations(range(6)):
            if not (adj[u] >> v) & 1:
                continue
            roots = (r0, r1, r2, r3)
            ty = sum(
                ((adj[y] >> x) & 1) << (j * (j - 1) // 2 + i)
                for j, y in enumerate(roots)
                for i, x in enumerate(roots[:j])
            )
            pat = sum(
                (((color >> x) ^ (color >> roots[0])) & 1) << i
                for i, x in enumerate(roots[1:])
            )

            def cell(x, adj, roots, color):
                neighborhood = sum(
                    ((adj[x] >> r) & 1) << i for i, r in enumerate(roots)
                )
                return 2 * neighborhood + (((color >> x) ^ (color >> roots[0])) & 1)

            a, b = sorted(cell(x, adj, roots, color) for x in (u, v))
            if a != b:
                sign = 1 if ((color >> u) ^ (color >> v)) & 1 else -1
                blocks[ty, pat][a, b] += sign * int(w * den)
    best = (0, None, None)
    for root, pairs in sorted(blocks.items()):
        cells = sorted({x for edge in pairs for x in edge})

        # Every proposed switch is evaluated by exact addition over its
        # whole endpoint table, including profiles with a positive cost.
        def score(mask, pairs):
            return sum(
                w for (a, b), w in pairs.items() if ((mask >> a) ^ (mask >> b)) & 1
            )

        for start in [0] + [1 << c for c in cells]:
            mask = start
            val = score(mask, pairs)
            while True:
                nxt, new_mask = min(
                    (score(mask ^ (1 << c), pairs), mask ^ (1 << c)) for c in cells
                )
                if nxt >= val:
                    break
                mask, val = new_mask, nxt
            if val < best[0]:
                best = val, root, mask
    val, root, mask = best
    print(
        f"Exact four-root gain {Fraction(val, 720 * den)}, root graph and colours {root}, flip mask {mask}"
    )
    assert val < 0


if __name__ == "__main__":
    main()
