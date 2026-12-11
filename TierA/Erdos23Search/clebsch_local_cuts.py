"""Check why optimizing every single vertex does not certify the global cut floor."""

from collections import Counter
from fractions import Fraction

VERTICES = range(16)
STEPS = (1, 2, 4, 8, 15)
NEIGHBORS = [sum(1 << (i ^ s) for s in STEPS) for i in VERTICES]


def degrees(mask):
    """Return the number of incident monochromatic edges at each vertex."""
    return tuple((n & (mask if mask >> i & 1 else ~mask)).bit_count()
                 for i, n in enumerate(NEIGHBORS))


def check():
    for i in VERTICES:
        for j in range(i):
            # Adjacent vertices share no neighbor and every nonedge has one.
            assert bool(NEIGHBORS[i] >> j & 1) != bool(NEIGHBORS[i] & NEIGHBORS[j])
    local = Counter()
    minimum = 40
    for mask in range(1 << 15):  # fix the color of vertex 15
        d = degrees(mask)
        loss = sum(d) // 2
        minimum = min(minimum, loss)
        if max(d) <= 2:  # every single flip strictly increases the loss
            local[loss] += 1
    assert local == {8: 5, 12: 40} and minimum == 8
    mask = 32385
    orbit = [degrees(sum(((mask >> (i ^ t)) & 1) << i for i in VERTICES))
             for t in VERTICES]
    assert all(max(d) <= 2 and sum(d) == 24 for d in orbit)
    # Average the monochromatic neighbor mass over all 16 translations.
    assert all(Fraction(sum(d[i] for d in orbit), 16**2) == Fraction(3, 32)
               for i in VERTICES)
    parity = sum((i.bit_count() % 2) << i for i in VERTICES)
    assert sum(degrees(parity)) == 2 * minimum
    assert Fraction(2 * minimum, 16**2) < Fraction(2, 25) < Fraction(3, 32)
    print(f"Minimum {minimum} edges. Strict local optima by loss {dict(sorted(local.items()))}")


if __name__ == "__main__":
    check()
