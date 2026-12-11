"""Check exact upper bounds on optimal cut loss in the central edge range."""

from fractions import Fraction
from functools import cache
import gzip
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import collision, raw_coefficients
from graph_tables import edge_tables, moment_tables
from eight_rows import build_eight_tables, external_flag_moment, moment_row, rooted_row


def verify():
    q = max(collision(d, e) for d in range(1, 25) for e in range(d, 26 - d))
    assert q == Fraction(129097, 371450)
    edges, moments = edge_tables(), moment_tables()

    deletion, six_codes, roots8, graphs8 = build_eight_tables()

    @cache
    def moment_block(key):
        return external_flag_moment(graphs8, key)

    @cache
    def normalized(kind, key, args, m, minimum_loss, order):
        if kind in ('edge8', 'square8', 'cut8'):
            row = rooted_row(roots8, six_codes, kind, key, args, m, minimum_loss, q)
        elif kind in ('psd8', 'consecutive8'):
            row = moment_row(moment_block(key), kind, key, args)
        else:
            extra = args[0] if kind in ('cut', 'psd') else args
            row = raw_coefficients(edges, moments, q, kind, key, extra, m)
            if kind == 'cut':
                frequencies = edges[key][3]
                row = tuple(value + 120 * q.denominator * (minimum_loss - 26) * int(frequency)
                            for value, frequency in zip(row, frequencies))
            if order == 8:
                row = tuple(sum(row[j]*int(deletion[j, col]) for j in deletion[:,col].nonzero()[0])
                            for col in range(deletion.shape[1]))
        scale = max(map(abs, row))
        return tuple(Fraction(x, scale) for x in row)

    with gzip.open(Path(__file__).with_name('certificates.json.gz'), 'rt') as source:
        certificates = json.load(source)
    cases = set()
    for cert in certificates:
        m, bound = cert['m'], cert['loss_bound']
        assert type(m) is int and 87 <= m <= 104
        assert type(bound) is int and bound in (25, 26, 27) and (m, bound) not in cases
        cases.add((m, bound))
        order = cert.get('order', 7)
        assert order in (7, 8)
        total = [Fraction()] * (107 if order == 7 else 410)
        for descriptor, multiplier in cert['terms']:
            kind, key, *tail = descriptor
            assert kind in ('cut', 'psd', 'eq', 'int') or order == 8 and kind in (
                'cut8', 'psd8', 'edge8', 'square8', 'consecutive8')
            assert type(multiplier) is int and (kind in ('eq', 'edge8') or multiplier >= 0)
            args = tuple(tuple(v) if isinstance(v, list) else v for v in tail)
            key = tuple(key) if isinstance(key, list) else key
            row = normalized(kind, key, args, m if kind in ('eq', 'edge8') else 0,
                             bound + 1 if kind in ('cut', 'cut8') else 0, order)
            assert len(row) == len(total)
            total = [x + multiplier * y for x, y in zip(total, row)]
        assert min(total) > 0 and min(total) == Fraction(cert['min_scaled'])
        print(f'{m} edges, loss at most {bound}, all {len(total)} coefficients positive')
    assert all((m, 27) in cases for m in range(87, 105))
    assert all((m, 26) in cases for m in range(87, 105))
    assert all((m, 25) in cases for m in [87, 88, 89, 90, 100, 101, 102, 103, 104])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run the checker with Python assertions enabled.')
    verify()
