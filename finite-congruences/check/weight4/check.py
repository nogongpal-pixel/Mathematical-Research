"""Exact elimination and coefficient checks for the weight-four section.

Run with Python 3.9 or newer, no external packages.
Model ID: GPT-6 (exact ID unavailable).
"""
from collections import Counter
from fractions import Fraction
from itertools import product

from relations import (R, L, double_rows, evaluate, factor, monomial, new_rows,
                       ordinary_rows, sum_key, ONE)


def accumulate(row, terms, scale=1):
    for key, value in terms:
        a = row.get(key, 0) + scale*value
        if a:
            row[key] = a
        else:
            row.pop(key, None)


def priority(key):
    prefix, weights, _ = key
    return (int(prefix == ''), 0 if prefix == 'M' else len(weights), key)


class Basis:
    """Sparse Gaussian elimination. Never rescale an input row.

    On acceptance of a row the coefficient at the chosen column is its
    pivot. Prior pivot entries that can survive lie strictly to its right
    in decreasing column priority. Sorting the selected rows and columns
    by pivot priority gives a triangular minor after row additions.
    """
    def __init__(self):
        self.pivots = {}
        self.determinant = 1

    def reduce(self, terms, insert=False):
        r = {}
        accumulate(r, terms)
        while r:
            if insert:
                k = max(r, key=priority)
            else:
                candidates = [k for k in r if k in self.pivots]
                if not candidates:
                    break
                k = max(candidates, key=priority)
            b = self.pivots.get(k)
            if b is None:
                self.pivots[k] = r
                self.determinant *= r[k]
                return k
            accumulate(r, b.items(), -Fraction(r[k], b[k]))
        return None if insert else r

    def rank(self):
        return len(self.pivots)

    def columns(self):
        return Counter((k[0], len(k[1])) for k in self.pivots)


def check_weight_two():
    low = Basis()
    for a, b in product(R, repeat=2):
        for _, row in double_rows(2, 1, a, b, ''):
            low.reduce(row, True)
    assert low.rank() == 16 and abs(low.determinant) == 180
    print('Weight two, rank and absolute minor:', low.rank(), abs(low.determinant))
    for c in (0, 1):
        word = (L, ((c, ONE),))
        for axis in (0, 1):
            terms = [(key, val[axis]) for point in (0, 2)
                     for key, val in evaluate(word, point)]
            a, b = factor(c)
            terms.extend([(monomial((1, 1)), -a[axis]), (monomial((2,)), -b[axis])])
            assert not low.reduce(terms)


def examples():
    omega = sum_key((1, 3), (0, 0))
    psi = sum_key((1, 1, 2), (0, 0, 0))
    b2, d = monomial((2, 2)), monomial((4,))
    return [
        [(sum_key((1, 3), (2, 0)), 4), (omega, -2), (d, 1)],
        [(sum_key((1, 1, 2), (1, 2, 1)), 36), (psi, 4), (omega, 2),
         (d, -2), (b2, 1)],
        [(sum_key((1, 1, 2), (1, 2, 3)), 72), (psi, -40), (omega, -32),
         (d, -1), (b2, -10)],
    ]


def columns():
    for prefix, w in (('AA', 2), ('B', 2), ('A', 3), ('', 4)):
        for depth in (2, 3):
            for weights in product(range(1, w), repeat=depth):
                if sum(weights) == w:
                    for indices in product(R, repeat=depth):
                        yield sum_key(weights, indices, prefix)
    for weights in [(1, 1, 1, 1), (1, 1, 2), (2, 2), (1, 3), (4,)]:
        yield monomial(weights)


def check():
    if not __debug__:
        raise RuntimeError("Run without optimization to enable exact checks")
    check_weight_two()
    all_columns = set(columns())
    assert len(all_columns) == 373
    basis = Basis()
    projected = Basis()
    concrete = Basis()
    projected_examples = Basis()
    rows = list(ordinary_rows())
    extra = list(new_rows())
    assert len(extra) == 6
    assert len(rows) == 1132
    print('Ordinary rows:', len(rows))
    for stage, group in enumerate((rows, extra)):
        for row in group:
            assert all(key in all_columns and isinstance(n, int) for key, n in row)
            pivot = basis.reduce(row, True)
            projected.reduce([(key, n) for key, n in row if key[0] == ''], True)
            if stage:
                print('Transform pivot:', pivot)
            else:
                concrete.reduce(row, True)
                projected_examples.reduce([(k, n) for k, n in row if k[0] == ''], True)
        counts = basis.columns()
        print('Full system: rank', basis.rank(), 'absolute minor', abs(basis.determinant))
        print('Weight-four projection:', projected.rank(), 'triples',
              projected.columns()['', 3], 'double-only', projected.columns()['', 2])
        print('Projected absolute minor:', abs(projected.determinant))
        assert counts['', 3] == projected.columns()['', 3] == (189, 191)[stage]
        assert counts['', 2] == projected.columns()['', 2] == (46, 47)[stage]
        assert projected.rank() == (235, 238)[stage]
        assert abs(projected.determinant) == (2**42*3, 2**53*3**4)[stage]
        assert basis.rank() == (361, 365)[stage]
        assert abs(basis.determinant) == (2**63 * 3**7, 2**79 * 3**11)[stage]
    complement = all_columns.difference(basis.pivots)
    expected = {key for key in all_columns if key[0] == 'M'}
    expected.update((sum_key((1, 3), (0, 0)), sum_key((1, 1, 2), (0, 0, 0)),
                     sum_key((1, 2), (0, 0), 'A')))
    assert complement == expected
    for row in examples():
        assert not basis.reduce(row)
        assert concrete.reduce(row, True) is not None
        assert projected_examples.reduce([(k, n) for k, n in row if k[0] == ''], True) is not None
    print('Ordinary rows plus the three examples, absolute minor:', abs(concrete.determinant))
    assert concrete.rank() == 364
    print('Projection with examples, rank and absolute minor:',
          projected_examples.rank(), abs(projected_examples.determinant))
    assert projected_examples.rank() == 238
    assert abs(projected_examples.determinant) == 2**46*3**7
    print('PASS. Both operator factors, all three congruences, and elimination ranks.')


if __name__ == '__main__':
    check()
