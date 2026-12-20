"""Emit explicit integer combinations for all three weight-four identities.

Run with Python >= 3.9 and redirect standard output to a JSON file.
All arrays use zero-based indices. No external dependencies.
Model ID: GPT-6 (exact ID unavailable).
"""
import json
import sys
from fractions import Fraction
from math import lcm

from check import accumulate, columns, examples, priority
from relations import ordinary_rows, new_rows


def column_label(key):
    prefix, weights, residues = key
    if prefix == 'M':
        names = {(1, 1, 1, 1): 'A^4', (1, 1, 2): 'A^2*B', (2, 2): 'B^2',
                 (1, 3): 'A*C', (4,): 'D'}
        return names[weights]
    factor = {'A': 'A*', 'B': 'B*', 'AA': 'A^2*', '': ''}[prefix]
    return factor + 'H' + ''.join(map(str, weights)) + '(' + ','.join(map(str, residues)) + ')'


def sparse(vector):
    """A canonically ordered list of [index, coefficient] pairs."""
    return [[i, vector[i]] for i in sorted(vector) if vector[i]]


def integer_rows(rows, positions):
    for raw in rows:
        row = {}
        accumulate(row, ((positions[k], n) for k, n in raw))
        yield sparse(row)


def certificate():
    keys = sorted(columns(), key=priority, reverse=True)
    labels = list(map(column_label, keys))
    positions = {k: i for i, k in enumerate(keys)}
    rows = list(integer_rows(list(ordinary_rows()) + list(new_rows()), positions))
    targets = list(integer_rows(examples(), positions))
    assert len(set(labels)) == len(labels) == 373
    assert len(rows) == 1138 and len(targets) == 3

    # For each basis vector remember its coordinates in the original rows.
    # Operations on coordinates exactly mirror those on rows.
    pivots = {}
    for n, vector in enumerate(rows):
        value = dict(vector)
        provenance = {n: 1}
        while value:
            j = min(value)
            if j not in pivots:
                pivots[j] = (value, provenance)
                break
            other, expansion = pivots[j]
            t = Fraction(value[j], other[j])
            accumulate(value, other.items(), -t)
            accumulate(provenance, expansion.items(), -t)
    assert len(pivots) == 365

    combinations = []
    scales = []
    for vector in targets:
        value = dict(vector)
        combination = {}
        while value:
            j = min(value)
            other, expansion = pivots[j]
            t = Fraction(value[j], other[j])
            accumulate(value, other.items(), -t)
            accumulate(combination, expansion.items(), t)
        scale = lcm(*(x.denominator for x in combination.values()))
        coefficients = {i: (x*scale).numerator for i, x in combination.items()}
        assert all(x*scale == coefficients[i] for i, x in combination.items())
        scales.append(scale)
        combinations.append(sparse(coefficients))
    return dict(columns=labels, rows=rows, targets=targets,
                combinations=combinations, scales=scales)


def verify(data):
    """Recompute every coordinate of every certificate using integers alone."""
    width = len(data['columns'])
    rows = data['rows']
    assert width == 373 and len(rows) == 1138
    assert len(data['targets']) == len(data['combinations']) == len(data['scales']) == 3

    def valid(entries, size):
        last = -1
        for index, coefficient in entries:
            assert type(index) is int and last < index < size
            assert type(coefficient) is int and coefficient != 0
            last = index

    for row in rows:
        valid(row, width)
    for target, combination, scale in zip(data['targets'], data['combinations'], data['scales']):
        valid(target, width)
        valid(combination, len(rows))
        assert type(scale) is int and scale > 0
        unit = scale
        for p in (2, 3):
            while unit % p == 0:
                unit //= p
        assert unit == 1
        lhs = [0]*width
        rhs = [0]*width
        for i, a in combination:
            for j, b in rows[i]:
                lhs[j] += a*b
        for j, b in target:
            rhs[j] = scale*b
        assert lhs == rhs


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without optimization to enable exact checks')
    packet = json.dumps(certificate(), separators=(',', ':'))
    verify(json.loads(packet))
    sys.stdout.write(packet + '\n')
