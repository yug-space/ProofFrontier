"""Independently replay the pentagon-transversal cover and its edge-price lower bound."""
import re
from itertools import product
from pathlib import Path

from TripartiteProfiles import best_cut


def relabel(vertex, permutation, swap=False):
    if vertex < 5:
        return permutation[vertex]
    shore, mask = divmod(vertex-5, 32)
    mapped = sum(1 << permutation[i] for i in range(5) if mask >> i & 1)
    return 5 + 32*(shore ^ swap) + mapped


def run():
    cycle = [(i,j) for i in range(5) for j in range(i+1,5) if j-i in (1,4)]
    masks = [m for m in range(32) if all((m >> i & m >> j & 1) == 0 for i,j in cycle)]
    edges = cycle + [(i,5+32*s+m) for i,s,m in product(range(5),range(2),masks) if m >> i & 1]
    edges += [(5+x,37+y) for x,y in product(masks,repeat=2) if not x & y]
    assert (len(masks), len(edges)) == (11,116)
    lean = (Path(__file__).resolve().parents[1]/'LeafBridge'/'PentagonPacking.lean').read_text()
    table = lean.split('private def cuts : Certificate := [',1)[1].split(']',1)[0]
    cuts = [(int(c),int(w)) for c,w in re.findall(r'\((\d+),(\d+)\)',table)]
    assert len(cuts) == 40 and sum(w for _,w in cuts) == 240
    loss = [sum(w for cut,w in cuts if (cut >> i ^ cut >> j) & 1 == 0) for i,j in edges]
    assert max(loss) == 60

    # Nonzero prices on one representative of each edge orbit in the search labeling.
    # Relabel once so cycle edges use the cyclic order 0,1,2,3,4 of the Lean certificate.
    representatives = [(0,6,2),(0,8,1),(5,38,1),(5,40,1),(6,39,1),(6,61,1)]
    labeling = (0,3,2,1,4)
    prices = {}
    for a,b,price in representatives:
        i,j = relabel(a,labeling),relabel(b,labeling)
        for shift,direction,swap in product(range(5),(-1,1),(False,True)):
            p = [(shift+direction*t)%5 for t in range(5)]
            edge = tuple(sorted((relabel(i,p,swap),relabel(j,p,swap))))
            assert prices.setdefault(edge,price) == price
    assert prices.keys() <= set(edges) and sum(prices.values()) == 80
    # Anchor-anchor prices vanish. After fixing the five anchor bits, the two
    # other shores reduce to a bipartite minimum cut with terminal capacities.
    minimum, cut = best_cut(5,[(i,j,w) for (i,j),w in prices.items()])
    assert minimum == 20
    print(f'{len(edges)} edges, {len(cuts)} cuts; worst loss 60/240. '
          f'Minimum against the 80-unit edge prices is {minimum}.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run()
