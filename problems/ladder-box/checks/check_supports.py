"""Reconstruct one- and two-gap corrections from H_i. Finite check only."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, prod


def support(axis, cutoff, i, j=None):
    # Gaps in the positive part of entry i, minus entry j if present.
    a = {(axis, m) for m in range(cutoff + 1, i + 1)}
    if j is not None:
        if j <= cutoff:
            a.update((axis, m) for m in range(j, cutoff + 1))
        else:
            a.difference_update((axis, m) for m in range(cutoff + 1, j + 1))
    return frozenset(a)


def inventory(n, k, p):
    def rate(g):
        axis, m = g
        return m if m <= (k, p)[axis] else n + 1 - m

    singles, squares, pairs = Counter(), Counter(), Counter()
    used = set()
    for i in range(1, n + 1):
        forms = defaultdict(list)

        def insert(j, a, b):
            face = support(0, k, i, a) | support(1, p, i, b)
            if len(face) <= 2:
                den = 0 if i <= k else i
                typ = '1' if j == den else 'Y' if not j else 'X' if not den else 'W'
                forms[face].append((typ, j))

        insert(0, None, None)
        for j in range(1, i+1):
            insert(j, j, None)
            insert(j, None, j)
            insert(j, j, j)
        assert len(forms[frozenset()]) == 1 and forms[frozenset()][0][0] == '1'
        singleton = {}
        for face, values in forms.items():
            assert len(values) == 1
            if len(face) == 1:
                g, = face
                assert g not in used
                used.add(g)
                typ, j = values[0]
                singleton[g] = (typ, j)
                singles[typ] += rate(g)
                squares[typ] += rate(g)**2
        faces = {f for f in forms if len(f) == 2}
        faces.update(map(frozenset, combinations(singleton, 2)))
        for face in faces:
            front = sorted(singleton[g] for g in face if g in singleton)
            tag = ''.join(u for u, _ in front)
            cross, j = forms[face][0] if face in forms else ('-', None)
            if tag == 'XX':
                assert all(a == j for _, a in front)
            if tag in ('X', 'W', 'Y') and cross != '-':
                assert front[0][1] != j
            pairs[tag, cross] += prod(rate(g) for g in face)
    return singles, squares, pairs


def expected(n, k, p):
    h, l, r = p-k, n-k, n-p
    d, e = int(h == 0), int(h == 1)
    singles = {'X': k*(1+d), 'Y': l*(1-d), '1': p*(1-d)+r*(1+d),
               'W': sum(range(r+1, l))}
    squares = {'X': k*k*(1+d), 'Y': l*l*(1-d), '1': p*p*(1-d)+r*r*(1+d),
               'W': sum(j*j for j in range(r+1, l))}
    pairs = {
        ('', 'X'): k*(k-1)*(1+d)+p*(p-1)*e,
        ('X', 'X'): k*(k-1)*(1+d),
        ('XX', 'X'): k*k*d,
        ('Y', 'W'): k*l*(1-d),
        ('1Y', '1'): l*p*e,
        ('W', 'Y'): l*(l-1)*(1-d-e),
        ('W', 'W'): sum(j*(j+1) for j in range(r+1, l-1)),
        ('', '1'): p*(p-1)*(1-d-e)+l*(l-1)*e+r*(r-1)*(1+d),
        ('1W', '-'): p*(r+1)*(1-d-e),
        ('11', 'Y'): r*r*d,
        ('1', 'W'): r*r*(1-d),
        ('', 'W'): sum(j*j for j in range(1, r)),
    }
    return tuple(Counter(s) for s in (singles, squares, pairs))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    bound = 20
    sectors = 0
    for n in range(1, bound+1):
        for k in range(n+1):
            for p in range(k, n+1):
                observed = inventory(n, k, p)
                target = expected(n, k, p)
                assert observed == target, (n, k, p, observed, target)
                sectors += 1
    assert sectors == comb(bound+3, 3)-1
    print(f"Supports verified for all {sectors} sorted sign sectors at n=1,...,{bound}.")
