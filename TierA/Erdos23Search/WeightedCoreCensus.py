"""Replay exact per-edge cut covers on the House of Graphs maximal triangle-free census."""
import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
TOTAL = (0, 1, 1, 1, 2, 3, 4, 6, 10, 16, 31, 61, 147, 392, 1274, 5036, 25617, 164796)
TWIN_FREE = (0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 2, 4, 8, 24, 91, 441, 2728, 22078)
SOURCE_HASHES = (
    "8f7267a1baef8643999b631a637f635a3953b8c6eb0eff2bf8dcf2404f0fde3c",
    "9e756ede7237c75df63bdc75e2123b387a86a20a640677bf33807af7d8f735ec",
    "3980388e198937919c7486dbd50b70ce2cf19e812a17a14e52a3f1b42623d997",
    "76f2679536249c72326c75e88e60ac360eb3e875c5dc4d3518f05d1ee6ca052a",
    "0d90b67ff0f6f67dcfe2e3538f284bc068f838906ed60c4173c46517ee2a8c72",
    "e8eb334bee9d85817637113ee7dfde33bf2216152ab4096321a1505e434a3423",
    "fa5428ee8f328e06ca924c13318bcb767c58a68826a6b1ababbed1a597279526",
    "15632008ed6b6cc705e341a35f70879890eec3ef0f8434208c8f156072dc5832",
    "69e4453c6be4360fa48094039885fe6743d69a957e44ccc14be2ba74e5be6f8f",
    "cf963c33c9a9faf0f804ba1622011d26b7db13f2f5a0ecdc2ea9c07940be2a9f",
    "971b6a02bd9359448f097bc46d60c2eaa5c189db48fbbc589d57c3cabceaa8f8",
    "c7b1fe8c93da7168450b61732f75be5498601fa3118cafba842d96a0b51202a4",
    "1e504f8b2abe97907012502b8ad74d8133514ed65e14f4a8700f06ccc2edb6d5",
    "caaa9002e8a8745f7a9936e408c2e63355dda7a64307879356f782be4d84e210",
    "06778f56871771eaa9bf563b825ff4c7fe9b117288f10bded479b3c8254a51eb",
)


def decode(row):
    n = ord(row[0]) - 63
    bits = "".join(f"{ord(ch) - 63:06b}" for ch in row[1:])
    assert 1 <= n <= 62 and len(row) == 1 + (n * (n - 1) // 2 + 5) // 6
    assert all(63 <= ord(ch) <= 126 for ch in row[1:])
    neighbors, edges, k = [0] * n, [], 0
    for j in range(n):
        for i in range(j):
            if bits[k] == "1":
                edges.append((i, j))
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
            k += 1
    assert "1" not in bits[k:]
    # An existing edge has zero common neighbors. A missing edge must have one.
    for j in range(n):
        for i in range(j):
            assert bool(neighbors[i] >> j & 1) != bool(neighbors[i] & neighbors[j])
    return neighbors, edges


def upper_bound(n, edges, mixture):
    assert mixture
    assert all(isinstance(mask, int) and 0 <= mask < 1 << (n - 1)
               and isinstance(mult, int) and mult > 0 for mask, mult in mixture)
    denominator = sum(mult for _, mult in mixture)
    numerator = max((sum(mult for mask, mult in mixture if ((mask >> i) ^ (mask >> j)) & 1 == 0)
                     for i, j in edges), default=0)
    return Fraction(numerator, denominator)


def dual_minimum(n, edges, weights):
    """Visit all cuts in Gray order, updating edges touching the flipped vertex."""
    assert len(weights) == len(edges)
    assert all(isinstance(w, int) and w >= 0 for w in weights) and sum(weights) > 0
    incident = [[] for _ in range(n)]
    for (i, j), w in zip(edges, weights, strict=True):
        incident[i].append((j, w))
        incident[j].append((i, w))
    cost = lowest = sum(weights)
    old = 0
    for index in range(1, 1 << (n - 1)):
        mask = index ^ (index >> 1)
        changed = (mask ^ old).bit_length() - 1
        for neighbor, weight in incident[changed]:
            if ((mask >> neighbor) ^ (mask >> changed)) & 1:
                cost -= weight
            else:
                cost += weight
        lowest = min(lowest, cost)
        old = mask
    return Fraction(lowest, sum(weights))


def replay(official):
    manifest = json.loads(gzip.decompress((ROOT / "WeightedCoreCensus.json.gz").read_bytes()))
    certificates = dict(manifest["covers"])
    exceptions = dict(manifest["exceptions"])
    used, total, barriers = 0, 0, 0
    print(" n     graphs    covers   barriers    largest passing rate")
    for n in range(1, len(TOTAL)):
        data = manifest["catalogues"][str(n)].encode("ascii")
        if n <= 2:
            assert data == (b"@\n" if n == 1 else b"A_\n")
        else:
            assert sha256(data).hexdigest() == SOURCE_HASHES[n - 3]
            if official:
                url = f"https://houseofgraphs.org/data/mtf/MTF_N{n}.g6"
                with urlopen(url, timeout=30) as downloaded:
                    assert downloaded.read() == data
        rows = data.decode("ascii").splitlines()
        assert len(rows) == len(set(rows)) == TOTAL[n]
        bounds, failures = [], 0
        for line, row in enumerate(rows, 1):
            neighbors, edges = decode(row)
            assert len(neighbors) == n
            if len(set(neighbors)) < n:
                continue
            exception = exceptions.pop(row, None)
            mixture = certificates.pop(row) if exception is None else exception["mix"]
            bound = upper_bound(n, edges, mixture)
            if exception is not None:
                lower = dual_minimum(n, edges, exception["dual"])
                assert lower == bound and lower > Fraction(800, 3197)
                assert (n, line, lower) == (17, 81087, Fraction(35, 139))
                print(f"Order {n}, source line {line}: exact edge-cover obstruction {lower}.")
                failures += 1
            else:
                assert bound <= Fraction(1, 4) < Fraction(800, 3197)
                bounds.append(bound)
        assert len(bounds) + failures == TWIN_FREE[n]
        print(f"{n:2d}    {len(rows):6d}     {len(bounds):5d}   {failures:3d}    {max(bounds, default='—')}")
        used += len(bounds) + failures
        barriers += failures
        total += len(rows)
    assert not certificates and not exceptions
    assert (total, used, barriers) == (197398, 25381, 1)
    print(f"{total} maximal representatives, {used} twin-free. "
          f"{used - barriers} qualifying covers and {barriers} exact edge-cover obstructions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--official", action="store_true", help="compare all source bytes to live copies")
    replay(parser.parse_args().official)
