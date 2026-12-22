"""Direct rational check of the A3 dimension in He, Li, Yang (arXiv:2103.02796)."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm


def add_scaled(target, source, factor):
    """target += factor * source, deleting zero entries."""
    for index, x in source.items():
        value = target.get(index, 0) + factor * x
        if value:
            target[index] = value
        else:
            target.pop(index, None)


def product(p, q):
    """Polynomials map exponent triples to coefficients."""
    terms = {}
    for (a, b, c), x in p.items():
        for (i, j, k), y in q.items():
            m = (a+i, b+j, c+k)
            terms[m] = terms.get(m, 0) + x*y
    return {m: x for m, x in terms.items() if x}


def derivative(p, axis):
    result = {}
    for exponents, x in p.items():
        n = exponents[axis]
        if n:
            m = list(exponents)
            m[axis] -= 1
            result[tuple(m)] = x*n
    return result


def echelon(rows):
    """Return independent rows spanning the same Q-row space, indexed by pivot."""
    pivots = {}
    for original in sorted(rows, key=len):
        row = original.copy()
        while row:
            j = max(row)
            c = row[j]
            if j not in pivots:
                # Make the pivot positive and the row primitive.
                g = gcd(*row.values()) * (1 if c > 0 else -1)
                if g != 1:
                    row = {k: x // g for k, x in row.items()}
                pivots[j] = row
                break
            u = pivots[j][j]
            if c % u == 0:
                add_scaled(row, pivots[j], -c // u)
            else:
                # Multiplication by u preserves the span over Q.
                row = {k: v*u for k, v in row.items()}
                add_scaled(row, pivots[j], -c)
                g = gcd(*row.values())
                if g > 1:
                    row = {k: v // g for k, v in row.items()}
    return pivots


def nullspace(n, rows):
    """Construct an integral basis over Q by clearing denominators per column."""
    pivots = echelon(rows)
    basis = []
    dim = 0
    for j in range(n):
        if j in pivots:
            row = {}
            for k, c in pivots[j].items():
                if k != j:
                    add_scaled(row, basis[k], -c)
            t = pivots[j][j]
            if t != 1:
                row = {k: Fraction(x, t) for k, x in row.items()}
        else:
            row = {dim: 1}
            dim += 1
        basis.append(row)
    denominators = [1] * dim
    for row in basis:
        for k, v in row.items():
            denominators[k] = lcm(v.denominator, denominators[k])
    for row in basis:
        for k, v in row.items():
            value = v * denominators[k]
            assert value.denominator == 1
            row[k] = value.numerator
    free = [j for j in range(n) if j not in pivots]
    for k, j in enumerate(free):
        assert basis[j] == {k: denominators[k]}
    for constraint in rows:
        residual = {}
        for j, c in constraint.items():
            add_scaled(residual, basis[j], c)
        assert not residual
    return dim, basis


def wedge_rows(letters):
    """Compute dlog(L_i) wedge dlog(L_j) times the product of all letters."""
    count = len(letters)
    rows = {}
    for i, j in combinations(range(count), 2):
        multiplier = {(0, 0, 0): 1}
        for k, p in enumerate(letters):
            if k not in (i, j):
                multiplier = product(multiplier, p)
        for a, b in combinations(range(3), 2):
            def term(r, s):
                return product(derivative(letters[i], r), derivative(letters[j], s))
            minor = term(a, b)
            add_scaled(minor, term(b, a), -1)
            for m, value in product(multiplier, minor).items():
                row = rows.setdefault((a, b, m), {})
                row[i*count+j] = value
                row[j*count+i] = -value
    print('Polynomial coefficient rows:', len(rows))
    return list(echelon(rows.values()).values())


def extensions(basis, count, wedges):
    """Contract the old final slot and the new letter against each wedge row."""
    for p in range(0, len(basis), count):
        for wedge in wedges:
            row = {}
            for ij, x in wedge.items():
                i, j = divmod(ij, count)
                for a, value in basis[p+i].items():
                    col = a*count+j
                    row[col] = row.get(col, 0) + x*value
            yield {k: x for k, x in row.items() if x}


def main(limit):
    u, v, w = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    one = (0, 0, 0)
    letters = [
        {u: 1}, {v: 1}, {w: 1},
        {one: 1, u: -1}, {one: 1, v: -1}, {one: 1, w: -1},
        {one: 1, (1, 0, 1): -1}, {one: 1, (0, 1, 1): -1},
        {one: 1, u: -1, v: -1, (1, 1, 1): 1},
    ]
    count = len(letters)
    wedges = wedge_rows(letters)
    print('Wedge rank:', len(wedges))
    first = [{u: 1}, {v: 1}, {w: 1}]
    dim = len(first)
    basis = [{first.index(p): 1} if p in first else {} for p in letters]
    dims = [dim]
    print('weight  variables  rank  dimension')
    print(f'{1:6} {count:10} {count-dim:5} {dim:10}')
    for weight in range(2, limit+1):
        n = count*dim
        rows = list(extensions(basis, count, wedges))
        if weight == limit:
            # Only the rank is required at the final weight.
            # Place sparse columns near the largest index to limit fill-in.
            freq = Counter(j for row in rows for j in row)
            order = sorted(freq, key=lambda j: -freq[j])
            index = {j: i for i, j in enumerate(order)}
            rows = [{index[j]: x for j, x in row.items()} for row in rows]
            dim = n - len(echelon(rows))
        else:
            dim, basis = nullspace(n, rows)
        dims.append(dim)
        print(f'{weight:6} {n:10} {n-dim:5} {dim:10}', flush=True)
    for k, dim in enumerate(dims, 1):
        assert 2*dim == 3*4**(k-1) + 4*3**(k-1) - 2**(k-1)
    print('All intermediate kernel bases checked. All dimensions match.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', nargs='?', type=int, default=6)
    limit = parser.parse_args().limit
    if limit < 1 or not __debug__:
        parser.error('Use a positive weight and Python without -O.')
    main(limit)
