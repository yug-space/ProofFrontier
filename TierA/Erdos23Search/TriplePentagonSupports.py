"""Verify the zero-one support bound on every triple of marked pentagons."""

import argparse
import hashlib
import itertools
import subprocess
from fractions import Fraction
from pathlib import Path

import pynauty
from challenger_pentagon import pentagons
from WeightedCoreCensus import decode


def partitions(adjacency):
    cycles = {sum(1 << i for i in cycle): cycle for cycle in pentagons(adjacency)}
    for first_mask, first in cycles.items():
        if not first_mask & 1:
            continue
        rest = 32767 ^ first_mask
        for second_mask, second in cycles.items():
            third_mask = rest ^ second_mask
            if (
                not second_mask & first_mask
                and second_mask < third_mask
                and third_mask in cycles
            ):
                yield first, second, cycles[third_mask]


def marked_certificate(edges):
    # Mark each tile by adjacency to an auxiliary vertex of a different color.
    adj = {i: [] for i in range(18)}
    all_edges = edges + [(i, 15 + i // 5) for i in range(15)]
    for a, b in all_edges:
        adj[a].append(b)
        adj[b].append(a)
    g = pynauty.Graph(
        18, adjacency_dict=adj, vertex_coloring=[set(range(15)), {15, 16, 17}]
    )
    return pynauty.certificate(g)


def main(binary):
    root = Path(__file__).resolve().parent
    catalog = [
        row.split()[0]
        for row in (root / "blowups" / "census.tsv").read_text().splitlines()
        if row.startswith("N")
    ]
    raw = ("\n".join(catalog) + "\n").encode()
    assert (
        len(catalog) == 5036
        and hashlib.sha256(raw).hexdigest()
        == "1e504f8b2abe97907012502b8ad74d8133514ed65e14f4a8700f06ccc2edb6d5"
    )
    marked = set()
    jobs = []
    partition_total = 0
    graphs = 0
    for graph6 in catalog:
        adjacency, _ = decode(graph6)
        has_partition = False
        for tiles in partitions(adjacency):
            has_partition = True
            partition_total += 1
            vertices = list(itertools.chain.from_iterable(tiles))
            edges = [
                (i, j)
                for i, j in itertools.combinations(range(15), 2)
                if adjacency[vertices[i]] >> vertices[j] & 1
            ]
            key = marked_certificate(edges)
            if key in marked:
                continue
            marked.add(key)
            jobs.append(f"{len(edges)} " + " ".join(f"{u} {v}" for u, v in edges))
        graphs += has_partition
    assert (graphs, partition_total, len(jobs)) == (1933, 49011, 12337)
    result = subprocess.run(
        [binary],
        text=True,
        input="\n".join(jobs) + "\n",
        capture_output=True,
        check=True,
    )
    scores = [list(map(int, row.split())) for row in result.stdout.splitlines()]
    assert len(scores) == len(jobs)
    assert all(Fraction(a, b) == Fraction(1, 25) for a, b, _, _ in scores)
    peak = max(Fraction(c, d) for _, _, c, d in scores)
    assert peak == Fraction(8, 225)
    print(
        f"{graphs} maximal graphs, {partition_total} tile partitions, {len(jobs)} marked isomorphism classes, {len(jobs) * 32767} supports. Overall maximum 1/25. Maximum for eligible maximal templates {peak}."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    main(parser.parse_args().binary.resolve())
