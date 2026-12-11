"""Verify independent-set repairs by recounting the edges of each candidate cut."""
from ThreeColorCuts import maximal_independent_sets
from WeightedCoreCensus import decode
from PairSurplusSearch import RECORD, WEIGHTS
from TransversalThreshold import INSTANCES
from PrismSeparation import RECORD as PRISM


def replay(rows, weights):
    sets = maximal_independent_sets(rows)
    edges = [(i, j) for i, row in enumerate(rows) for j in range(i) if row >> j & 1]
    assert all(not rows[i] & rows[j] for i, j in edges)
    full = (1 << len(rows)) - 1
    mass = lambda mask: sum(w for i, w in enumerate(weights) if mask >> i & 1)
    degree = [mass(row) for row in rows]
    edge_mass = sum(weights[i]*weights[j] for i, j in edges)

    def loss(cut):
        return sum(weights[i]*weights[j] for i, j in edges if (cut >> i ^ cut >> j) & 1 == 0)

    roots = set(rows)
    stage = {cut: loss(cut) for cut in roots}
    best = [min(stage.values())]
    for step in range(2):
        following = {}
        for cut, old in stage.items():
            if step == 0:
                assert old == edge_mass - sum(weights[i]*degree[i] for i in range(len(rows)) if cut >> i & 1)
            # Use actual same-color neighbor mass for either orientation of a vertex.
            gain = [weights[i]*(2*mass(row & (cut if cut >> i & 1 else full ^ cut))-degree[i])
                    for i, row in enumerate(rows)]
            profitable = sum(1 << i for i, g in enumerate(gain) if g > 0)
            for independent in sets:
                flip = independent & profitable
                candidate = cut ^ flip
                predicted = old - sum(g for i, g in enumerate(gain) if flip >> i & 1)
                if candidate not in following:
                    following[candidate] = loss(candidate)
                assert following[candidate] == predicted
        stage = following
        best.append(min(stage.values()))
    return tuple(best)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    clebsch = [sum(1 << (i ^ d) for d in (1, 2, 4, 8, 15)) for i in range(16)]
    assert replay(clebsch, [1]*16) == (15, 11, 8)
    print('Clebsch: 15, 11, 8 (target 10)')
    for name, record, weights in [('pair witness', RECORD, WEIGHTS)] + [
        ('prism', PRISM, w) for w in INSTANCES
    ]:
        rows, _ = decode(record)
        results = replay(rows, weights)
        assert 25*results[1] <= sum(weights)**2
        print(name, sum(weights),results,'target',sum(weights)**2//25)
