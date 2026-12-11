"""Exact alternating cuts for a marked pentagon triple with two adjacent exceptional weights."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
import tempfile

from TriplePentagonTransfer import all_cuts, attaining_x, ratios, template_text

TARGET = F(1, 25)
ROOT = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def template_edges(graph):
    numbers = list(map(int, graph.split()))
    edges = tuple(zip(numbers[1::2], numbers[2::2], strict=True))
    assert len(edges) == numbers[0]
    return edges


def coefficients(edges, u, v, cuts):
    assert (u, v) in edges
    methods = {}
    for mask in cuts:
        missed = [(i, j) for i, j in edges if not ((mask >> i ^ mask >> j) & 1)]
        d = int((u, v) in missed)
        b = sum(u in e for e in missed) - d
        c = sum(v in e for e in missed) - d
        a = len(missed) - b - c - d
        methods.setdefault((a, b, c, d), mask)
    # Every coefficient multiplies a nonnegative monomial.
    return {q: m for q, m in methods.items() if not any(
        q != r and all(i <= j for i, j in zip(r, q)) for r in methods)}


def weighted_loss(edges, u, v, x, y, mask):
    weights = [F(1)] * 15
    weights[u], weights[v] = x, y
    return sum(weights[a]*weights[b] for a,b in edges if not ((mask >> a ^ mask >> b) & 1))


def replay_peak(graphs, cuts, witness):
    value, s, x, graph, u, v = witness
    edges = template_edges(graphs[graph-1])
    forced = [m for m in cuts if (m >> u ^ m >> v) & 1]
    assert min(weighted_loss(edges, u, v, x, s-x, m) for m in forced) == value*(13+s)**2
    return len(forced)


@cache
def polar(q, p, r, denominator):
    # In homogeneous coordinates P=(13h,x,y), this is twice the polarization
    # of 169 ((13h+x+y)^2 - denominator (a h^2 + b h x + c h y + d xy)).
    a, b, c, d = q
    h1, x1, y1 = p
    h2, x2, y2 = r
    return 338*sum(p)*sum(r) - denominator*(
        2*a*h1*h2 + 13*b*(h1*x2 + x1*h2)
        + 13*c*(h1*y2 + y1*h2) + 169*d*(x1*y2 + y1*x2))


def midpoint_numerators(corners):
    # Double the common denominator, so the original vertices' numerators double.
    a, b, c = [tuple(2*i for i in p) for p in corners]
    ab, bc, ca = [tuple(x+y for x,y in zip(corners[i], corners[(i+1) % 3])) for i in range(3)]
    return ((a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca))


def certify_triangle(methods, corners, denominator, depth=0):
    for q in methods:
        if all(polar(q, u, v, denominator) >= 0 for u, v in combinations_with_replacement(corners, 2)):
            return 1, depth
    assert depth < 8, ("uncovered triangle", corners)
    results = [certify_triangle(methods, t, denominator, depth+1) for t in midpoint_numerators(corners)]
    return sum(count for count, _ in results), max(d for _, d in results)


def certify_segment(methods):
    # Bound eight on x+y=2. The three values are the two diagonal and
    # one off-diagonal polar evaluations of twice (8 - cut cost) on [0,2].
    for a, b, c, d in methods:
        intercept = 2*(8-a-2*c)
        slope = b-c+2*d
        if min(intercept, intercept-2*slope, intercept-4*slope+8*d) >= 0:
            return
    raise AssertionError("Missing fixed-sum cut")


def selected_cases(binary, data, critical):
    with tempfile.TemporaryDirectory() as directory:
        selectors = Path(directory) / "frontiers.txt"
        selectors.write_text("".join(str(len(row)) + " " + " ".join(
            str(i) for cut in row for i in cut) + "\n" for row in critical))
        out = subprocess.run([binary, "--adjacent-select", selectors], input=data,
                             stdout=subprocess.PIPE, check=True).stdout.splitlines()
    assert len(out) == len(set(out))
    return [tuple(map(int, r.split())) for r in out]


def verify(binary, path):
    data = template_text(path)
    graphs, masks = data.splitlines(), all_cuts()
    stream = subprocess.run([binary, "--adjacent"], input=data, stdout=subprocess.PIPE,
                            check=True).stdout.splitlines()
    totals, uncovered = [0, 0], [[0, 0], [0, 0]]
    peaks = [[None, None], [None, None]]
    critical, middle, fixed_middle = [], [], []
    for line in stream:
        value = tuple(map(int, line.split()))
        assert len(value) == 9 + 3*value[8] and value[8] > 0
        row = tuple(zip(value[9::3], value[10::3], value[11::3], strict=True))
        scores = ratios(row)
        if scores[0][0] > F(1, 28):
            middle.append(row)
        if scores[1][0] > F(8, 225):
            fixed_middle.append(row)
        if scores[0][0] > TARGET:
            critical.append(row)
        for cycle in (0, 1):
            n, graph, u, v = value[4*cycle:4*cycle+4]
            totals[cycle] += n
            if not n:
                continue
            for mode, (ratio, s) in enumerate(scores):
                uncovered[cycle][mode] += n * (ratio > TARGET)
                if peaks[cycle][mode] is None or peaks[cycle][mode][0] < ratio:
                    x = attaining_x(row, s, ratio)
                    peaks[cycle][mode] = ratio, s, x, graph, u, v
    assert totals == [261535, 185055] and len(stream) == 59306
    assert uncovered == [[49, 1], [0, 0]]
    assert [[p[0] for p in entry] for entry in peaks] == [
        [F(7,169), F(37,900)], [TARGET, TARGET]]
    for cycle in (0, 1):
        for mode, peak in enumerate(peaks[cycle]):
            assert replay_peak(graphs, masks, peak) == (400 if cycle else 250)
            print(f"cycle={cycle}, fixed_sum={mode}, forced maximum={peak[0]}, "
                  f"s={peak[1]} x={peak[2]} graph,u,v={peak[3:]}")
    matches = selected_cases(binary, data, critical)
    assert len(matches) == 49
    results = Counter()
    for graph, u, v, cycle in matches:
        assert not cycle
        methods = coefficients(template_edges(graphs[graph-1]), u, v, masks)
        results[certify_triangle(methods, ROOT, 25)] += 1
    assert results == {(10, 3): 49}

    # These five-cut covers put exactly 1/5 of edge mass in the mean,
    # and their guarantee remains valid on any edge-deleted source.
    covers = {
        4133: (21946, 13490, 9942, 26964, 11914),
        4134: (21946, 5810, 9942, 19284, 11914),
        4157: (14170, 9810, 10966, 11924, 5450),
        11939: (18618, 10930, 5718, 23188, 11978),
    }
    for graph, family in covers.items():
        assert all(min(m, 32767 ^ m) in masks for m in family)
        for u, v in template_edges(graphs[graph-1]):
            assert sum(not ((m >> u ^ m >> v) & 1) for m in family) == 1
    assert F(3197, 100000) < F(8, 225) < F(1, 28)

    matches = selected_cases(binary, data, middle)
    assert len(matches) == 438
    covered = 0
    for graph, u, v, _ in matches:
        if graph in covers:
            covered += 1
        else:
            methods = coefficients(template_edges(graphs[graph-1]), u, v, masks)
            certify_triangle(methods, ROOT, 28)
    assert covered == 48

    matches = selected_cases(binary, data, fixed_middle)
    assert len(matches) == 237
    covered = 0
    for graph, u, v, _ in matches:
        if graph in covers:
            covered += 1
        else:
            methods = coefficients(template_edges(graphs[graph-1]), u, v, masks)
            certify_segment(methods)
    assert covered == 45
    edges = template_edges(graphs[1002-1])
    assert (0, 1) in edges and F(2*len(edges), 225) == F(68, 225)
    assert min(weighted_loss(edges, 0, 1, 1, 1, m) for m in masks) == 8

    # Equality is attained by the balanced blowup of C5 using two adjacent unit vertices.
    edges = template_edges(graphs[4157-1])
    assert (0, 1) in edges
    assert min(weighted_loss(edges, 0, 1, 1, 1, m) for m in masks) == 9
    # The only forced-crossing failure at sum two has strictly positive weights.
    edges = template_edges(graphs[10575-1])
    u, v, x, y = 4, 10, F(3,4), F(5,4)
    assert weighted_loss(edges, u, v, x, y, 0) == F(587,16)
    assert min(weighted_loss(edges, u, v, x, y, m) for m in masks
               if (m >> u ^ m >> v) & 1) == F(37,4)
    assert min(weighted_loss(edges, u, v, x, y, m) for m in masks) == F(63,16)
    print(f"{len(stream)} forced-cut frontiers and {sum(totals)} adjacent pairs. "
          "All 49 exceptions pass with all alternating cuts: 10 triangles each, depth 3. "
          "Sharp all-density alternating maximum = 1/25.")
    print("Middle band, including all subgraphs: arbitrary x,y at most 1/28; "
          "x+y=2 has sharp maximum 8/225.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--classes", type=Path)
    args = parser.parse_args()
    verify(args.binary.resolve(), args.classes)
