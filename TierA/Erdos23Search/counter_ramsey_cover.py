"""Replay the fractional cut covers, edge-weight duals and seven Ramsey template maps."""

import hashlib
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import binary_moment_obstruction

CERTIFICATE = Path(__file__).with_suffix(".json")
CATALOGUE_SHA256 = "3286c5366ddc70f349c3f7e798d7acbc79dc026c7abe0c8f406cad41ca990361"


def edges_of(rows):
    n = len(rows)
    for i, adj in enumerate(rows):
        assert 0 <= adj < 1 << n and not adj & (1 << i)
        for j in range(i):
            assert (adj >> j & 1) == (rows[j] >> i & 1)
            if adj >> j & 1:
                assert not adj & rows[j]
                yield i, j


def decode_g6(record):
    n = ord(record[0]) - 63
    assert n == 17
    bits = "".join(f"{ord(c) - 63:06b}" for c in record[1:])
    pairs = [(i, j) for i in range(n) for j in range(i)]
    assert len(bits) - len(pairs) < 6 and "1" not in bits[len(pairs) :]
    return [pair for pair, b in zip(pairs, bits) if b == "1"]


def check_template(template):
    rows = template["rows"]
    edges = list(edges_of(rows))
    assert len(rows) == 17
    assert all(
        rows[i] >> j & 1 or rows[i] & rows[j]
        for i in range(len(rows))
        for j in range(i)
    )
    assert not any(
        all(not (rows[i] >> j & 1) for i, j in combinations(group, 2))
        for group in combinations(range(17), 6)
    )
    cuts = template["cut_counts"]
    assert all(0 <= side < 1 << 17 and w > 0 for side, w in cuts)
    upper = max(
        sum(w for side, w in cuts if (side >> i ^ side >> j) & 1 == 0) for i, j in edges
    )
    upper_bound = Fraction(upper, sum(w for _, w in cuts))
    dual = template["dual"]
    assert len(dual) == len(edges) and min(dual) >= 0 and sum(dual) > 0
    best = min(
        sum(w for (i, j), w in zip(edges, dual) if (mask >> i ^ mask >> j) & 1 == 0)
        for mask in range(1 << 16)
    )
    assert Fraction(best, sum(dual)) == upper_bound == Fraction(template["optimum"])
    return upper_bound


def main():
    certificate = json.loads(CERTIFICATE.read_text())
    templates = certificate["templates"]
    assert templates[1]["rows"] == list(binary_moment_obstruction.NEIGHBOURS)
    print("Exact minimax loss fractions:", [str(check_template(t)) for t in templates])
    catalogue = certificate["catalogue"]
    # McKay's complete order-17 Ramsey(3,6) graph6 archive, including its final newline.
    raw = "".join(entry["g6"] + "\n" for entry in catalogue).encode()
    assert len(catalogue) == 7 and hashlib.sha256(raw).hexdigest() == CATALOGUE_SHA256
    for entry in catalogue:
        rows, f = templates[entry["template"]]["rows"], entry["f"]
        assert sorted(f) == list(range(17))
        assert all(rows[f[i]] >> f[j] & 1 for i, j in decode_g6(entry["g6"]))
    print("All seven catalogue representatives map to the two certified templates.")


if __name__ == "__main__":
    main()
