"""Certify the alternating bound for thirteen ones and two arbitrary nonnegative weights."""

import argparse
import hashlib
import subprocess
import tempfile
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path

CLASS_SHA = "80118673426735cb1fda9ae012012d5e8dc7a60f7ebcf6125b649be3b6c8b974"
CLASS_COUNT = 12337


def template_text(path):
    if path:
        content = path.read_bytes()
    else:
        import itertools

        from TriplePentagonSupports import decode, marked_certificate, partitions

        census = Path(__file__).resolve().parent / "blowups" / "census.tsv"
        catalog = [r.split()[0] for r in census.read_text().splitlines() if r.startswith("N")]
        assert len(catalog) == 5036
        seen, rows = set(), []
        for graph in catalog:
            graph_adj, _ = decode(graph)
            for tiles in partitions(graph_adj):
                vs = tuple(itertools.chain.from_iterable(tiles))
                edges = [(u, v) for u, v in itertools.combinations(range(15), 2)
                         if graph_adj[vs[u]] >> vs[v] & 1]
                key = marked_certificate(edges)
                if key in seen:
                    continue
                seen.add(key)
                rows.append(f"{len(edges)} " + " ".join(f"{u} {v}" for u, v in edges))
        content = ("\n".join(rows) + "\n").encode()
    assert len(content.splitlines()) == CLASS_COUNT
    assert hashlib.sha256(content).hexdigest() == CLASS_SHA
    return content


def upper_lines(row):
    # At fixed s=x+y, a single cut is bounded by a+max(b,c)s.
    # Two cuts with opposite b-c slopes can be mixed to make b=c.
    slopes = {}
    for a, b, c in row:
        m = max(b, c)
        slopes[m] = min(slopes.get(m, a), a)
    for a, b, c in row:
        if b <= c:
            continue
        for d, e, f in row:
            if e >= f:
                continue
            num1, num2 = f - e, b - c
            den = num1 + num2
            m = F(num1*b + num2*e, den)
            intercept = F(num1*a + num2*d, den)
            slopes[m] = min(slopes.get(m, intercept), intercept)
    return sorted(((F(m), F(a)) for m, a in slopes.items()), reverse=True)


def lower_hull(lines):
    # On increasing s, the active affine upper bound has decreasing slope.
    hull = []
    for m, a in lines:
        while hull:
            previous_m, previous_a, previous_start = hull[-1]
            start = (a - previous_a) / (previous_m - m)
            if previous_start is None or start > previous_start:
                break
            hull.pop()
        hull.append((m, a, start if hull else None))
    for i, (m, a, start) in enumerate(hull):
        end = hull[i+1][2] if i+1 < len(hull) else None
        if end is None or end >= 0:
            yield m, a, max(0, start or 0), end


def ratios(row):
    hull = tuple(lower_hull(upper_lines(row)))
    peak, fixed = (F(0), F(0)), None
    for m, a, start, end in hull:
        # Derivative of (a+ms)/(13+s)^2 has the sign of 13m-2a-ms.
        s = max(start, 13 - 2*a/m) if m else start
        if end is not None:
            s = min(s, end)
        peak = max(peak, ((a+m*s)/(13+s)**2, s))
        if start <= 2 and (end is None or 2 <= end):
            fixed = (a+2*m) / 225
    assert fixed is not None
    return peak, (fixed, F(2))


def attaining_x(row, s, target):
    # Check feasibility of every affine inequality at the proposed maximum.
    lo, hi = F(0), s
    for a, b, c in row:
        rhs = target*(13+s)**2 - a - c*s
        if b > c:
            lo = max(lo, rhs / (b-c))
        elif b < c:
            hi = min(hi, rhs / (b-c))
        else:
            assert rhs <= 0
    assert lo <= hi
    return lo


def all_cuts():
    return [m for m in range(1 << 14) if all(
        sum(((m >> (5*t+i)) ^ (m >> (5*t+(i+1) % 5))) & 1 for i in range(5)) == 4
        for t in range(3))]


@dataclass
class Peak:
    ratio: F = F(0)
    s: F = F(0)
    x: F = F(0)
    witness: tuple = ()

    def update(self, result, row, witness):
        value, s = result
        if value > self.ratio:
            self.ratio, self.s = value, s
            self.x = attaining_x(row, s, value)
            self.witness = witness

    def replay(self, graphs, erased, cuts):
        graph, u, v = self.witness
        input_edges = list(map(int, graphs[graph-1].split()))
        edges = set(zip(input_edges[1::2], input_edges[2::2], strict=True))
        assert len(edges) == input_edges[0] and ((u, v) in edges) == erased
        edges.discard((u, v))
        weights = [F(1)] * 15
        weights[u], weights[v] = self.x, self.s - self.x
        weighted = [(i, j, weights[i]*weights[j]) for i,j in edges]
        loss = min(sum(w for i,j,w in weighted if not ((m >> i ^ m >> j) & 1)) for m in cuts)
        assert loss / (13+self.s)**2 == self.ratio
        return 2*sum(w for _, _, w in weighted) / (13+self.s)**2


def verify(binary, path):
    data = template_text(path)
    result = subprocess.run([binary], input=data, stdout=subprocess.PIPE, check=True)
    counts = [0, 0]
    peaks = [[Peak(), Peak()], [Peak(), Peak()]]
    frontiers = 0
    critical = []
    for text in result.stdout.splitlines():
        raw = list(map(int, text.split()))
        number = raw[8]
        assert number > 0 and len(raw) == 9 + 3*number
        row = tuple(zip(raw[9::3], raw[10::3], raw[11::3], strict=True))
        assert all(min(t) >= 0 for t in row)
        scores = ratios(row)
        if scores[0][0] > F(1, 28) or scores[1][0] > F(8, 225):
            critical.append((row, raw[0] + raw[4]))
        for erased in (0, 1):
            count, graph, u, v = raw[4*erased:4*erased+4]
            if count:
                counts[erased] += count
                for peak, score in zip(peaks[erased], scores, strict=True):
                    peak.update(score, row, (graph, u, v))
        frontiers += 1
    assert sum(counts) == 90 * CLASS_COUNT
    cuts, graphs = all_cuts(), data.splitlines()
    assert len(cuts) == 500
    for erased in (0, 1):
        for mode, peak in zip(("arbitrary", "sum=2"), peaks[erased], strict=True):
            density = peak.replay(graphs, erased, cuts)
            print(f"erased={erased} {mode}, {counts[erased]} pairs, maximum={peak.ratio}, "
                  f"s={peak.s} x={peak.x} graph,u,v={peak.witness} ordered density={density}")
    assert [[p.ratio for p in pair] for pair in peaks] == [
        [F(1, 25), F(1, 25)], [F(1, 28), F(8, 225)]
    ]
    assert counts == [848795, 261535] and frontiers == 72899

    # A dense completion could fall outside the band while its subgraph lies
    # inside. These certificates on the two exceptional completions survive
    # every deletion of edges, including deletion of the exceptional join.
    covers = {
        4155: [21882, 13650, 11990, 26804, 9802],
        4157: [14170, 9810, 10966, 11924, 5450],
    }
    for graph, mask_list in covers.items():
        fields = list(map(int, graphs[graph-1].split()))
        for m in mask_list:
            assert min(m, 32767 ^ m) in cuts
        for u, v in zip(fields[1::2], fields[2::2], strict=True):
            assert sum(not ((m >> u ^ m >> v) & 1) for m in mask_list) == 1
    with tempfile.TemporaryDirectory() as directory:
        selectors = Path(directory) / "exceptional-frontiers.txt"
        selectors.write_text("".join(
            str(len(row)) + " " + " ".join(str(x) for cut in row for x in cut) + "\n"
            for row, _ in critical))
        selected = subprocess.run([binary, "--select", selectors], input=data,
                                  stdout=subprocess.PIPE, check=True).stdout.splitlines()
    exceptions = [tuple(map(int, line.split())) for line in selected]
    assert len(exceptions) == sum(count for _, count in critical) == 61
    assert all(g in covers for g, _, _, _ in exceptions)
    assert F(3197, 100000) < F(8, 225) < F(1, 28)
    uniform = Peak(F(1, 25), F(2), F(1), (4157, 0, 5))
    assert uniform.replay(graphs, False, cuts) == F(2, 5)
    arbitrary_witness = Peak(F(1, 28), F(1), F(1, 2), (629, 3, 14))
    assert arbitrary_witness.replay(graphs, False, cuts) == F(15, 49)
    assert F(2486, 10000) < F(15, 49) < F(3197, 10000)
    fixed_witness = Peak(F(8, 225), F(2), F(1), (1002, 4, 6))
    assert fixed_witness.replay(graphs, False, cuts) == F(68, 225)
    assert F(2486, 10000) < F(68, 225) < F(3197, 10000)
    print(f"{frontiers} distinct Pareto frontiers; {len(exceptions)} above middle-band bounds")
    print("Sharp middle-band maxima over the entire subgraph family: "
          "1/28 for arbitrary x,y (witness #629, x=y=1/2, ordered density 15/49); "
          "8/225 for x+y=2 (witness #1002, x=y=1, ordered density 68/225).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--classes", type=Path, help="Use the fingerprinted marked-template stream")
    args = parser.parse_args()
    verify(args.binary.resolve(), args.classes)
