"""Check the Singer–Zhao comparison in Section 5 of manuscript B.

    https://arxiv.org/pdf/1512.03691v1#page=16 (last display, finite side)
    https://doi.org/10.5281/zenodo.24769400 (p. 30, Section 10(3))

Singer and Zhao report the identity numerically in the 2015 preprint.
We evaluate their finite formula at a primitive fourth root i, i^2 = -1.
Thus we work in the factor F_p[x]/(x^2 + 1) of F_p[x]/(x^4 - 1).
For each prime p > 7 with p = 3 mod 4 we compare the resulting relation
with Jha's formula, taking both implicit residue arguments to be 1.

The certificate proves equivalence without assuming either vanishing.
The proof of the double-sum identity itself is separate.

Run with Python 3, standard library only. The first check uses integer
arithmetic. The second reproduces the choice of rows and determinant
by exact rational elimination.

All indices are positive integers < p. Subscripts r,s,t label residues
modulo 4, in increasing order of the summation indices. X_rs and Y_rs
sum 1/(jk^2) and 1/(j^2k) over j<k, respectively. H_rst sums 1/(jkl)
over j<k<l. D_rs is q/4 times the sum of 1/(jk) over j<k.

Write Z_m(r) for the sum of j^(-m) over j=r mod 4. Put
    q = (2^(p-1)-1)/p, E = Z_2(1), R = qE/4, b = Z_3(1)/7, c = (q/4)^3.
Then Z_1(r) = alpha[r] q/4, Z_2(r) = beta[r] E, Z_3(r) = gamma[r] b.
Indeed reflection gives Z_m(3-r) = (-1)^m Z_m(r). The total vanishes.
Doubling mod p maps the classes 0,1 bijectively onto even integers,
so Z_m(0)+Z_m(2) = 2^m (Z_m(0)+Z_m(1)). The even reciprocal sum is -q
by expansion of 2^p modulo p^2. These identities give the three vectors.

In the row construction, each group starts with a product split into
strict orders and ties, then a reflection. The remaining rows follow
from partial fractions. For j+k+l=p pair (j,k) or (l,k) using
1/(jk)=(1/j+1/k)/(j+k). For j+k<p expand 1/(jk^2) as
1/(k^2(j+k))+(1/j+1/k)/(j+k)^2 or replace k by p-k.
For k<l and j+l<p, pair (j,l), then (j,k) in the term retaining j,
or replace j by p-j. Finally sum 1/(jk) over j+k<p in two ways.
"""

from fractions import Fraction
from itertools import product

alpha = (-3, 1, -1, 3)
beta = (-1, 1, 1, -1)
gamma = (-9, 7, -7, 9)
R, b, c = 112, 113, 114  # Column indices after X, Y, H and D.


def X(r, s):
    return 4 * (r % 4) + s % 4


def Y(r, s):
    return 16 + X(r, s)


def H(r, s, t):
    return 32 + 16 * (r % 4) + X(s, t)


def D(r, s):
    return 96 + X(r, s)


def vec(*terms):
    """A column index alone has coefficient 1. Add repeated entries."""
    row = [0] * 115
    for term in terms:
        k, x = term if isinstance(term, tuple) else (term, 1)
        row[k] += x
    return row


rows = []
for r, s in product(range(4), repeat=2):
    h = (3-r-s) % 4
    rows.append(vec(X(r,s), Y(s,r), (R, -alpha[r]*beta[s]),
                    (b, (r == s)*gamma[r])))
    rows.append(vec(X(r,s), Y(3-s,3-r)))
    rows.append(vec(X(r,r+s), X(s,r+s), (X(h,h+s), -1), (X(s,h+s), -1)))
    rows.append(vec(Y(s,r+s), X(s,r+s), X(r,r+s), (X(r,3-s), -1)))
for r, s, t in product(range(4), repeat=3):
    rows.append(vec(H(r,s,t), H(s,r,t), H(s,t,r), (Y(r,t), int(r == s)),
                    (X(s,t), int(r == t)), (D(s,t), -alpha[r])))
    rows.append(vec(H(r,s,t), H(3-t,3-s,3-r)))
    rows.append(vec(H(s,t,r+t), H(r,r+s,r+t), H(s,r+s,r+t), H(s,t,3-r)))
for r, s in product(range(4), repeat=2):
    rows.append(vec(D(r,s), D(s,r), (c, -alpha[r]*alpha[s]),
                    (R, (r == s)*beta[r])))
    rows.append(vec(D(r,s), (D(3-s,3-r), -1)))
    rows.append(vec(D(r,r+s), D(s,r+s), D(r,3-s)))

# Delta = X_01 + X_00/3 + 3R - 11b. Work with an integral multiple.
three_delta = vec((X(0,1), 3), X(0,0), (R, 9), (b, -33))


def rot(x, y, n):
    """Multiply x + i*y by i^n and return its two coordinates."""
    return [(x, y), (-y, x), (-x, -y), (y, -x)][n % 4]


# S is left minus right in the last display on p. 16. The first color
# of a Singer–Zhao value is attached to the largest summation index.
re, im = vec(), vec()
for r, s in product(range(4), repeat=2):
    re[Y(r,s)], im[Y(r,s)] = 15, -66
for r, s, t in product(range(4), repeat=3):
    terms = [rot(1, 1, t+s), rot(-1, -2, t+s+r),
             rot(2, -2, t+r), rot(-3, 3, t)]
    re[H(r,s,t)] = -48 * sum(x for x, y in terms)
    im[H(r,s,t)] = -48 * sum(y for x, y in terms)

# Each tuple is the zero-based row number and its integer coefficient.
real_cert = [(0, -3078), (1, 150), (3, -2220), (4, -3510), (5, 150), (6, 150), (7, 8178),
 (8, -13317), (9, 19509), (10, -150), (11, 150), (12, -4517), (13, 2297),
 (16, 1118), (17, 150), (19, -300), (20, 5094), (23, -150), (24, 150), (28, 150),
 (29, -450), (30, 7464), (31, 4667), (32, -1699), (36, 12693), (42, -15093),
 (43, 13467), (55, -14928), (64, 5448), (65, -960), (66, -4968), (67, -668),
 (68, -1440), (69, 3087), (70, 2299), (71, 1716), (72, 6474), (73, -2147),
 (74, 9262), (76, 6196), (77, 2400), (78, -10434), (79, -4374), (80, 720),
 (81, 21603), (82, -4131), (83, -17760), (84, 25818), (85, -6453), (86, -3948),
 (87, 13275), (88, 4951), (89, -960), (90, 11280), (91, -4773), (92, -24900),
 (93, 31998), (94, -9246), (96, -1680), (97, -3486), (100, 2797), (101, 11016),
 (102, -2714), (103, -5031), (104, -11634), (105, 30186), (106, 1920), (107, 20928),
 (108, -1920), (109, -9742), (112, -3398), (113, 480), (115, -10278), (116, -3183),
 (117, -1512), (118, 8883), (119, -6399), (121, -6441), (123, -21888), (124, 18588),
 (126, 2607), (127, -13122), (130, -12393), (133, -19359), (135, 159), (136, 14853),
 (137, -9120), (138, 2034), (139, -14319), (140, 23898), (142, -27738),
 (145, -10458), (147, 2223), (148, 8391), (149, -3840), (150, -960), (151, -15093),
 (152, 3786), (154, 5760), (157, -29226), (160, -19742), (163, -8274), (166, 1986),
 (168, 1326), (171, -3300), (173, -6240), (183, 9864), (213, 13896)]
imag_cert = [(0, -2598), (1, -330), (3, 1620), (4, -6150), (5, -330), (6, -330), (7, 858),
 (8, 12723), (9, -13731), (10, 330), (11, -330), (12, 6923), (13, -5303),
 (16, -4562), (17, -330), (19, 660), (20, -7866), (23, 330), (24, -330), (28, -330),
 (29, 990), (30, -8856), (31, -7253), (32, -1619), (36, -3027), (42, 14427),
 (43, -13053), (55, 17712), (64, 648), (65, -720), (66, -408), (67, 3572),
 (68, -480), (69, -6093), (70, 299), (71, 6156), (72, -5286), (73, 4973),
 (74, -9778), (76, -3964), (77, -720), (78, 246), (79, 2226), (80, -1920),
 (81, -9897), (82, 789), (83, -360), (84, -4182), (85, 4467), (86, 3852),
 (87, -17145), (88, -1129), (89, -2400), (90, -3480), (91, 1467), (92, 1380),
 (93, -6882), (94, 1794), (96, 240), (97, 1194), (100, -1603), (101, -13224),
 (102, 2486), (103, 4809), (104, 1566), (105, -27174), (106, 240), (107, -19152),
 (108, -240), (109, 9298), (112, 5762), (113, 720), (115, 7842), (116, 1677),
 (117, 1368), (118, 2763), (119, -1299), (121, 14919), (123, 19392), (124, -11892),
 (126, -1053), (127, 6678), (130, 2367), (133, 13401), (135, 1059), (136, -3387),
 (137, -720), (138, 5514), (139, 4401), (140, -3702), (142, 5382), (145, 3582),
 (147, -957), (148, -4809), (149, -240), (150, 720), (151, 14427), (152, -7254),
 (154, 720), (157, 27894), (160, 3818), (163, -2874), (166, 1866), (168, 1206),
 (171, 3180), (173, 240), (183, -8616), (213, -12264)]


def check(cert, d, component, ratio):
    """Verify a combination of the original integer rows, column by column."""
    if len(rows) != 304 or any(len(row) != 115 for row in rows):
        raise ValueError("Wrong dimensions")
    for j in range(115):
        lhs = sum(m * rows[r][j] for r, m in cert)
        rhs = d * (component[j] - ratio * three_delta[j])
        if lhs != rhs:
            raise ValueError((j, lhs, rhs))


def check_basis():
    """Reproduce the lexicographically selected minor from Section 5."""
    # The excluded columns 0, 1, 112, 113, 114 are X_00, X_01, R, b, c.
    pivots = {}
    chosen = set()
    det = Fraction(1)
    for index, row in enumerate(rows):
        v = {j: Fraction(row[j]) for j in range(2, 112) if row[j]}
        for j, basis_row in pivots.items():
            if j in v:
                factor = v[j]
                for k, x in basis_row.items():
                    v[k] = v.get(k, 0) - factor * x
                    if not v[k]:
                        del v[k]
        if v:
            j = min(v)
            # Each inversion in the order of pivot columns changes the sign.
            det *= (-1) ** sum(k > j for k in pivots) * v[j]
            pivots[j] = {k: x / v[j] for k, x in v.items()}
            chosen.add(index)
    if len(chosen) != 110 or det != -(2**22) * 3**7 * 5:
        raise ValueError(("Wrong rank or determinant", len(chosen), det))
    if any(k not in chosen for k, _ in real_cert + imag_cert):
        raise ValueError("Certificate uses a discarded row")
    return det


if __name__ == "__main__":
    check(real_cert, 10, re, 192)
    check(imag_cert, 5, im, -192)
    print("PASS. Both integer certificates hold in all 115 columns.")
    print("PASS. Selected 110 of 304 rows. det A =", check_basis())
    print("For p>7, p=3 mod 4, S = 576(1-i) Delta over F_p[i].")
