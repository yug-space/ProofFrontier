"""Replay exact cut-cover barriers in the House of Graphs maximal triangle-free census."""

import argparse
import gzip
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

DATA = Path(__file__).with_suffix(".json")
SOURCES = {
    17: (164796, "06778f56871771eaa9bf563b825ff4c7fe9b117288f10bded479b3c8254a51eb"),
    18: (1337848, "0ee4c9a686d3aad0537f4e76249dd905627b6a6ef1c64c006582ebde93f1b184"),
}
TARGET = Fraction(800, 3197)


def read_graph(record):
    n = ord(record[0]) - 63
    assert n in SOURCES and all(63 <= ord(c) <= 126 for c in record)
    bits = "".join(f"{ord(c) - 63:06b}" for c in record[1:])
    edges = []
    positions = [(i, j) for j in range(n) for i in range(j)]
    for k, (i, j) in enumerate(positions):
        if bits[k] == "1":
            edges.append((i, j))
    padding = bits[n * (n - 1) // 2 :]
    assert len(padding) < 6 and "1" not in padding
    rows = [set() for _ in range(n)]
    for i, j in edges:
        rows[i].add(j)
        rows[j].add(i)
    assert all(rows[i].isdisjoint(rows[j]) for i, j in edges)
    assert all(
        j in rows[i] or rows[i] & rows[j]
        for i, j in itertools.combinations(range(n), 2)
    )
    assert len({frozenset(r) for r in rows}) == n
    return n, edges


def minimum(n, edges, weights):
    """Use binary reflected Gray order and fix the last vertex to color zero."""
    adj = [[] for _ in range(n)]
    for (i, j), weight in zip(edges, weights):
        adj[i].append((j, weight))
        adj[j].append((i, weight))
    cut = 0
    cost = best = sum(weights)
    for step in range(1, 1 << (n - 1)):
        v = (step & -step).bit_length() - 1
        for u, weight in adj[v]:
            cost += weight if ((cut >> u ^ cut >> v) & 1) else -weight
        cut ^= 1 << v
        best = min(best, cost)
    return best


def check(entry):
    n, edges = read_graph(entry["g6"])
    assert n == entry["order"]
    weights = entry["dual"]
    assert len(weights) == len(edges) and all(
        type(w) is int and w >= 0 for w in weights
    )
    cuts = entry["mix"]
    assert cuts and all(0 <= c < 1 << n and type(w) is int and w > 0 for c, w in cuts)
    assert sum(weights) == entry["total"] > 0
    optimum = Fraction(entry["optimum"])
    cost = minimum(n, edges, weights)
    assert Fraction(cost, sum(weights)) == optimum > TARGET
    mass = sum(k for _, k in cuts)
    edge_load = [
        sum(k for c, k in cuts if ((c >> i ^ c >> j) & 1) == 0) for i, j in edges
    ]
    assert Fraction(max(edge_load), mass) == optimum
    w = dict(zip(edges, weights))
    a, b, c, d = [w[e] for e in [(0, 5), (4, 5), (4, 9), (0, 9)]]
    assert a * c != b * d
    uniform = minimum(n, edges, [1] * len(edges))
    assert 25 * uniform <= n * n
    print(
        f"order {n}, line {entry['line']}: optimum {optimum}, "
        f"dual minimum {cost}/{sum(weights)}, primal maximum {max(edge_load)}/{mass}; "
        f"opposite products {a * c} and {b * d}; unweighted loss {uniform}/{n * n}."
    )


def verify_source(path, n, entries):
    raw = path.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    size, digest = SOURCES[n]
    assert hashlib.sha256(raw).hexdigest() == digest
    lines = raw.splitlines()
    assert len(lines) == size
    for item in entries:
        if item["order"] == n:
            assert lines[item["line"] - 1] == item["g6"].encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order17", type=Path, help="original graph6 listing")
    parser.add_argument(
        "--order18", type=Path, help="original graph6 listing, optionally compressed"
    )
    args = parser.parse_args()
    entries = json.loads(DATA.read_text())
    assert {(e["order"], e["line"]) for e in entries} == {
        (17, 81087),
        (18, 613321),
        (18, 617236),
    }
    for n, path in [(17, args.order17), (18, args.order18)]:
        if path:
            verify_source(path, n, entries)
    for entry in entries:
        check(entry)


if __name__ == "__main__":
    main()
