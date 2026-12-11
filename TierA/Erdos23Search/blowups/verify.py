"""Validate the recorded search. Use --replay for exhaustive C++ re-execution."""

import argparse
from collections import defaultdict
from hashlib import sha256
from math import comb
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
MAXIMAL_COUNTS = (0, 1, 1, 1, 2, 3, 4, 6, 10, 16, 31, 61, 147, 392, 1274, 5036)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exact_cut_cost(graph6, weights):
    """Direct bipartition enumeration on the attaining weight vector."""
    n = ord(graph6[0]) - 63
    bits = "".join(f"{ord(ch) - 63:06b}" for ch in graph6[1:])
    edges = []
    index = 0
    for v in range(n):
        for u in range(v):
            if bits[index] == "1":
                edges.append((u, v, weights[u] * weights[v]))
            index += 1
    return min(
        sum(w for u, v, w in edges if ((mask >> u) ^ (mask >> v)) & 1 == 0)
        for mask in range(1 << (n - 1))
    )


def check_house(labelg, n, bases):
    """Use nauty to compare classes up to relabeling against an independent inventory."""
    with urlopen(f"https://houseofgraphs.org/data/mtf/MTF_N{n}.g6", timeout=60) as source:
        published = source.read()

    def canonical(data):
        result = subprocess.run([labelg, "-q"], input=data, capture_output=True, check=True)
        return set(result.stdout.splitlines())

    left, right = canonical(bases), canonical(published)
    require(left == right and len(left) == MAXIMAL_COUNTS[n], f"House classes at {n}")


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--orders", nargs="+", type=int, choices=range(1, 16))
    parser.add_argument("--replay", action="store_true", help="rerun every allocation")
    parser.add_argument("--geng", type=Path, help="also regenerate all graphs (orders <=13)")
    parser.add_argument("--labelg", type=Path, help="compare classes with House of Graphs")
    args = parser.parse_args()
    data = (ROOT / "census.tsv").read_bytes()
    expected = (ROOT / "census.sha256").read_text().split()[0]
    require(sha256(data).hexdigest() == expected, "census file SHA-256")
    records = defaultdict(list)
    for row in data.decode("ascii").splitlines():
        graph, score, weights = row.split("\t")
        n = ord(graph[0]) - 63
        weights = tuple(map(int, weights.split(",")))
        require(len(weights) == n and min(weights) > 0 and sum(weights) == 25, "weights")
        records[n].append((graph, int(score), weights, row))

    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "blowup_search"
        if args.replay or args.geng:
            subprocess.run(
                ["c++", "-std=c++17", "-O3", ROOT / "blowup_search.cpp", "-o", binary],
                check=True,
            )
        for n in sorted(set(args.orders or range(1, 16))):
            rows = records[n]
            require(len(set(r[0] for r in rows)) == len(rows) == MAXIMAL_COUNTS[n], "row count")
            graph, score, weights, _ = max(rows, key=lambda r: r[1])
            require(exact_cut_cost(graph, weights) == score == (25 if n >= 5 else 0),
                    f"extremal witness at order {n}")
            bases = "".join(row[0] + "\n" for row in rows).encode("ascii")
            recorded = "".join(row[3] + "\n" for row in rows).encode("ascii")
            if args.labelg and n >= 3:
                check_house(args.labelg.resolve(), n, bases)
            if args.geng and n <= 13:
                # Stream the full census, which contains 20,797,002 rows at order 13.
                with subprocess.Popen([args.geng.resolve(), "-qt", str(n)],
                                      stdout=subprocess.PIPE) as generator:
                    result = subprocess.run([binary, "census"], stdin=generator.stdout,
                                            stdout=subprocess.PIPE, check=True)
                    generator.stdout.close()
                    require(generator.wait() == 0, f"geng at order {n}")
                require(result.stdout == recorded, f"full geng replay at order {n}")
            elif args.replay:
                result = subprocess.run([binary, "census"], input=bases,
                                        stdout=subprocess.PIPE, check=True)
                require(result.stdout == recorded, f"exhaustive weight replay at order {n}")
            print(f"order {n:2}: {len(rows):5} bases, "
                  f"{len(rows) * comb(24, n - 1):,} allocations, maximum {score}")


if __name__ == "__main__":
    main()
