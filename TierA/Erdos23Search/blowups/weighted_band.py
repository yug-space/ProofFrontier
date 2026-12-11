"""Search integer-weight blow-ups of the Xiang benchmark graphs in the open band."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np


def scan(records, seed=2305):
    rng = np.random.default_rng(seed)
    best = (Fraction(0), None)
    tested = 0
    for row in records:
        n, adj = row["n"], row["adj"]
        if n > 17:
            continue
        edges = [(u, v) for u in range(n) for v in range(u) if adj[u] & (1 << v)]
        assert all(not (a & (1 << i)) for i, a in enumerate(adj))
        assert all(
            ((adj[u] >> v) ^ (adj[v] >> u)) & 1 == 0 for u in range(n) for v in range(n)
        )
        assert all(adj[u] & adj[v] == 0 for u, v in edges)
        u, v = np.array(edges).T
        mask = np.arange(1 << (n - 1))[:, None]
        mono = (((mask >> u) & 1) == ((mask >> v) & 1)).astype(np.int32)
        assert len(edges) - int(mono.sum(axis=1).min()) == row["maxcut"]
        current = np.full(n, 5)
        seen = set()
        for _ in range(12):
            batch = [current.copy()]
            for _ in range(10):
                w = current.copy()
                a, b = rng.choice(n, size=2, replace=False)
                delta = min(w[a], int(rng.integers(1, 5)))
                w[a] -= delta
                w[b] += delta
                batch.append(w)
            batch.extend(rng.integers(1, 10, size=(5, n)))
            eligible = []
            for w in batch:
                key = tuple(w)
                if key in seen:
                    continue
                seen.add(key)
                m = int((w[u] * w[v]).sum())
                N = int(w.sum())
                if 1243 * N * N < 10000 * m and 20000 * m < 3197 * N * N:
                    eligible.append(w)
            if not eligible:
                continue
            weights = np.array(eligible, dtype=np.int32)
            costs = mono @ (weights[:, u] * weights[:, v]).T
            # Counts are far below the int32 limit, even at the largest weight.
            assert int(weights.sum(axis=1).max()) ** 2 < 2**30
            scores = [
                Fraction(int(k), int(w.sum()) ** 2)
                for k, w in zip(costs.min(axis=0), weights)
            ]
            index = scores.index(max(scores))
            current = weights[index].copy()
            if scores[index] > best[0]:
                best = scores[index], (row["name"], current.tolist())
            tested += len(scores)
    print(f"{tested} band weight vectors; maximum exact normalized loss {best}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, help="Xiang checkout's data directory")
    data = parser.parse_args().data
    records = []
    for name in ("adversarial_catalog", "ramsey_graphs"):
        records += json.loads((data / (name + ".json")).read_text())
    scan(records)
