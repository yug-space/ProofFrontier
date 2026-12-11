"""Replay adaptive edge-cover certificates using integer arithmetic."""

import gzip
import json
from fractions import Fraction
from pathlib import Path

from WeightedCoreCensus import decode


def check_tree(node, neighbors, edges, comparisons=()):
    n = len(neighbors)
    if "split" in node:
        i, j, p, q = node["split"]
        assert 0 <= i < n and 0 <= j < n and i != j and p > 0 and q > 0
        # q*w[i] <= p*w[j], or the reverse. Both include the equality face.
        left = check_tree(node["le"], neighbors, edges, (*comparisons, (i, j, p, q)))
        right = check_tree(node["ge"], neighbors, edges, (*comparisons, (j, i, q, p)))
        return left[0] + right[0], max(left[1], right[1])

    cuts = node["cuts"]
    assert cuts and all(0 <= mask < 1 << n and weight > 0 for mask, weight in cuts)
    denominator = sum(weight for _, weight in cuts)
    scores = {
        (i, j): sum(weight for mask, weight in cuts if (mask >> i ^ mask >> j) & 1 == 0)
        for i, j in edges
    }
    transfers = [
        (i, j, k, p, q)
        for i, j, p, q in comparisons
        for k in range(n) if neighbors[i] & neighbors[j] & (1 << k)
    ]
    for index, price in node["prices"]:
        assert 0 <= index < len(transfers) and price >= 0
        i, j, k, p, q = transfers[index]
        scores[tuple(sorted((i, k)))] -= price * q
        scores[tuple(sorted((j, k)))] += price * p
    bound = Fraction(max(scores.values()), denominator)
    assert bound == Fraction(node["bound"]) and bound <= Fraction(800, 3197)
    return 1, bound


def replay():
    trees = json.loads(Path(__file__).with_name("WeightedComparison.json").read_text())
    archive = Path(__file__).with_name("WeightedCoreCensus.json.gz")
    with gzip.open(archive, "rt") as source:
        census = json.load(source)
    assert trees.keys() == census["exceptions"].keys()
    for graph, tree in trees.items():
        vertices, edges = decode(graph)
        leaves, upper = check_tree(tree, vertices, edges)
        print(f"{graph}   {leaves} leaves, exact per-edge upper bound {upper} for product weights")
    return set(trees)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    replay()
