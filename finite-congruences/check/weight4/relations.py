"""Exact rows for the weight-four calculation. Python >= 3.9, standard library.
Model ID: GPT-6 (exact ID unavailable).

A column is (prefix, weights, normalized residues). The prefix '', 'A', 'AA'
or 'B' multiplies the sum by 1, A, A^2 or B. Prefix 'M' instead denotes a
monomial in the four depth-one quantities A,B,C,D of weights 1,2,3,4.
Rows are lists of (column, integer) pairs, with repetitions added.
"""
from itertools import product
from math import comb

R = range(4)
DEPTH_ONE = (None, (-3, 1, -1, 3), (-1, 1, 1, -1),
             (-9, 7, -7, 9), (-1, 1, 1, -1))
PREFIX = {2: 'B', 3: 'A', 4: ''}
FACTORS = {'': (), 'A': (1,), 'AA': (1, 1), 'B': (2,)}


def sum_key(weights, residues, prefix=''):
    assert len(weights) == len(residues)
    return prefix, tuple(weights), tuple(a % 4 for a in residues)


def monomial(weights):
    return 'M', tuple(sorted(weights)), ()


def double_rows(w, f, a, b, prefix):
    """Weights f,g with f+g=w. The same function handles the weight-two check."""
    g = w - f
    factors = FACTORS[prefix]

    def H(i, r, s):
        return sum_key((i, w-i), (r, s), prefix)

    def singles(r, s):
        return (monomial(factors + (f, g)), DEPTH_ONE[f][r] * DEPTH_ONE[g][s])

    key, v = singles(a, b)
    row = [(H(f, a, b), 1), (H(g, b, a), 1), (key, -v)]
    if a == b:
        row.append((monomial(factors + (w,)), DEPTH_ONE[w][a]))
    yield 'product', row
    yield 'reflection', [(H(f, a, b), 1), (H(g, 3-b, 3-a), -(-1)**w)]

    # j+k < p. Reflect k or expand 1/(j^f k^g).
    row = [(H(f, a, 3-b), (-1)**g)]
    for i in range(1, f+1):
        row.append((H(i, a, a+b), -comb(w-i-1, g-1)))
    for i in range(1, g+1):
        row.append((H(i, b, a+b), -comb(w-i-1, f-1)))
    yield 'triangle', row

    if a < 2 and b < 2:
        row = [(H(f, i, j), 1) for i, j in product(R, repeat=2)
               if i % 2 == a and j % 2 == b]
        key, v = singles(2*a, 2*b+1)
        row.extend([(H(f, 2*a, 2*b), -2**w), (H(f, 2*a+1, 2*b+1), -2**w),
                    (key, -2**w * v)])
        yield 'doubling', row


def triple_rows(w, f, g, h, a, b, c):
    prefix = PREFIX[w]

    def T(i, j, r, s, t):
        return sum_key((i, j, w-i-j), (r, s, t), prefix)

    def H(i, r, s):
        return sum_key((i, w-i), (r, s), prefix)

    yield 'reflection', [(T(f, g, a, b, c), 1), (T(h, g, 3-c, 3-b, 3-a), -(-1)**w)]
    # Single times double. Equal indices produce the last two terms.
    lower = 'AA' if w == 3 else PREFIX[w-f]
    row = [(T(f, g, a, b, c), 1), (T(g, f, b, a, c), 1),
           (T(g, h, b, c, a), 1), (sum_key((g, h), (b, c), lower), -DEPTH_ONE[f][a])]
    if a == b:
        row.append((H(f+g, a, c), 1))
    if a == c:
        row.append((H(g, b, c), 1))
    yield 'product', row

    # j+k < p and l < k. Expand first on j,k, then on j,l when needed.
    row = [(T(g, h, b, c, 3-a), -(-1)**f)]
    for i in range(1, h+1):
        row.append((T(g, i, b, c, a+c), comb(h+f-i-1, f-1)))
    for i in range(1, f+1):
        v = comb(h+f-i-1, h-1)
        for j in range(1, i+1):
            row.append((T(j, i+g-j, a, a+b, a+c), v*comb(i+g-j-1, g-1)))
        for j in range(1, g+1):
            row.append((T(j, i+g-j, b, a+b, a+c), v*comb(i+g-j-1, i-1)))
    yield 'triangle', row


def ordinary_rows():
    """Generate the rows with the doubling relations last."""
    last = []
    for w in (2, 3, 4):
        for a, b, f in product(R, R, range(1, w)):
            for prefix in (('B', 'AA') if w == 2 else (PREFIX[w],)):
                for kind, row in double_rows(w, f, a, b, prefix):
                    if kind == 'doubling':
                        last.append(row)
                    else:
                        yield row
    for w in (3, 4):
        for f, g, h in product((1, 2), repeat=3):
            if f+g+h == w:
                for a, b, c in product(R, repeat=3):
                    for _, row in triple_rows(w, f, g, h, a, b, c):
                        yield row
    yield from last


# Gaussian integer arithmetic uses (real coefficient, coefficient of I).
ONE = (1, 0)
POWERS = (ONE, (0, 1), (-1, 0), (0, -1))


def times(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


# A letter is a power of zeta represented by its exponent, or None for K.
# A linear combination of letters is a tuple of (letter, Gaussian integer).
K = ((None, ONE),)
L = ((0, ONE),)
M = ((2, ONE),)
J = ((0, ONE), (2, (-1, 0)))


def evaluate(word, z):
    """Expand an operator word at zeta^z, or at zero when z is None.

    A run K^(s-1) I_a gives a power s at the corresponding index.
    If successive indices are m,n from inside out, I_a contributes
    a^(m-n). At the innermost letter set m=0.
    """
    if z is None:
        return
    for letters in product(*word):
        weights = []
        exponents = []
        v = ONE
        count = 0
        for a, coefficient in letters:
            count += 1
            v = times(v, coefficient)
            if a is not None:
                weights.append(count)
                exponents.append(a)
                count = 0
        assert count == 0
        weights.reverse()
        exponents.reverse()
        for residues in product(R, repeat=len(weights)):
            exponent = z*residues[-1]
            for i, a in enumerate(exponents):
                exponent += a*((residues[i-1] if i else 0) - residues[i])
            yield sum_key(weights, residues), times(v, POWERS[exponent % 4])


def linear(word, z):
    """Return the Gaussian integer multiplying A at depth one."""
    x = y = 0
    for (_, weights, residues), (u, v) in evaluate(word, z):
        assert weights == (1,)
        k = DEPTH_ONE[1][residues[0]]
        x += k*u
        y += k*v
    return x, y


def factor(c):
    """Coefficients of A^2 and B in F_c(1)+F_c(-1), verified in check.py."""
    if c == 0:
        return (16, 0), (0, 0)
    assert c == 1
    return (12, 0), (2, 2)


def transformed(c, z):
    """The difference of the two sides of the polynomial identity.

    c and z are exponents 0,1 representing 1,zeta. For z=1 the
    transformed argument is zero; for z=zeta it is -zeta.
    """
    assert c in (0, 1) and z in (0, 1)
    C = ((c, ONE),)
    phi = J if c == 0 else ((3, (1, -1)), (0, (0, 1)), (2, (-1, 0)))

    def append(word, point, coeff=ONE, prefix=''):
        for (_, weights, residues), v in evaluate(word, point):
            yield (prefix, weights, residues), times(v, coeff)

    word = (K, J, L, C)
    yield from append(word, None if z == 0 else 3, (2, 0) if z == 0 else (1, -1))
    yield from append(word, 0, (-1, 0))
    yield from append(word, 2, (-1, 0) if z == 0 else (0, 1))
    yield from append((J, L, C), 0, linear((J,), z), 'A')
    for multiplier, prefix in zip(factor(c), ('AA', 'B')):
        yield from append((J, L), z, multiplier, prefix)
    yield from append((J, K, J), z, times((-1, 0), linear((C,), 0)), 'A')
    yield from append((J, K, K+M, phi), z)


def new_rows():
    # Real and I components, in the order in the paper.
    for c, z in ((0, 1), (1, 0), (1, 1)):
        terms = list(transformed(c, z))
        for index in (0, 1):
            yield [(key, coeff[index]) for key, coeff in terms if coeff[index]]
