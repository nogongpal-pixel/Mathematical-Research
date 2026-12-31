#!/usr/bin/env python3
"""Model ID: GPT-6 (exact ID unavailable).

Integer interval certificates for the second sunset branch. Run alongside
the compiled ambient helper. Python 3.9+ standard library, no float use.
"""
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
from subprocess import check_output

PREC = 1792
S = 1 << PREC
PROGRAM = Path(__file__).resolve().with_name("ambient")


def need(test, detail):
    if not test:
        raise ArithmeticError(detail)


class I:
    """Closed interval [a/S,b/S], with outward rounding."""
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        need(isinstance(a, int) and isinstance(b, int) and a <= b, (a, b))
        self.a, self.b = a, b

    def __add__(self, y):
        return I(self.a + y.a, self.b + y.b)

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        v = (self.a*y.a, self.a*y.b, self.b*y.a, self.b*y.b)
        return I(min(v) // S, -(-max(v) // S))

    def times(self, k):
        return I(min(self.a*k, self.b*k), max(self.a*k, self.b*k))

    def div(self, k):
        need(k > 0, k)
        return I(self.a // k, -(-self.b // k))

    def sign(self):
        return "+" if self.a > 0 else "-" if self.b < 0 else "?"


def integer(m):
    return I(S*m, S*m)


def error(num, den):
    need(num >= 0 and den > 0, (num, den))
    h = -(-num*S // den)
    return I(-h, h)


zero, one = integer(0), integer(1)


@lru_cache(None)
def log_small(p, q):
    need(q <= p <= 2*q and q > 0, (p, q))
    # log(p/q)=2 atanh((p-q)/(p+q)). The argument is at most 1/3.
    y = integer(p-q).div(p+q)
    v = zero
    for k in range(PREC//2 - 1, -1, -1):
        v = integer(2).div(2*k+1) + (y*y)*v
    return y*v + I(0, 1)


def log_ratio(p, q):
    e = 0
    while p > 2*q:
        q *= 2
        e += 1
    return log_small(p, q) + log_small(2, 1).times(e)


# Euler transformation of eta(j). Combine the finite triangular array.
def make_weights():
    a = (1 << PREC) - 1
    out = []
    for b in range(PREC):
        out.append((-a if b % 2 else a))
        a -= comb(PREC, b+1)
    need(a == 0, a)
    return out


WEIGHTS = make_weights()


@lru_cache(None)
def zeta(j):
    need(j >= 2, j)
    # WEIGHTS[b] includes the denominator-clearing factor 2^PREC = S.
    a = sum(w // (b+1)**j for b, w in enumerate(WEIGHTS))
    return I(a, a+PREC+1).times(1 << (j-1)).div((1 << (j-1))-1)


def exponential(x, n):
    E = [one]
    for j in range(1, n):
        E.append((x*E[-1]).div(j))
    return E


def appell(x, n):
    C = [one]
    for j in range(1, n):
        t = x*C[j-1]
        for i in range(2, j+1):
            t = t + (zeta(i)*C[j-i]).times(2 if i % 2 else -2)
        C.append(t.div(j))
    return C


def product(a, b):
    return [sum((a[i]*b[k-i] for i in range(k+1)), zero)
            for k in range(len(a))]


def parameters(n):
    if n == 6:
        return 9, 10, 1400
    if n == 10:
        return 3, 4, 600
    if n == 14:
        return 2, 3, 560
    if n < 26:
        return 3, 5, 27*n
    if n < 46:
        return 1, 2, 20*n
    if n < 62:
        return 9, 20, 17*n
    return 2, 5, 15*n


def volume_bound(n, p, q):
    # M(t)^2 <= 16 n^n ((n/2)!/n!)^2 (q/p-1)^(n-1) / pi^(n-2).
    a = 16 * n**n * factorial(n//2)**2 * (q-p)**(n-1) * 100**(n-2)
    b = factorial(n)**2 * p**(n-1) * 314**(n-2)
    k = 0
    while a*4**(k+1) < b:
        k += 1
    need(a*4**k < b and 1 <= k <= 100 and p < q, (n, k))
    D = 1 << k
    need(q < D*(q-p), "require 1/D < 1-z <= t")
    return k, D


def partial(n, p, q, k, M):
    rows = check_output([str(PROGRAM), *map(str, (n, p, q, k, M, PREC))],
                        text=True, timeout=300).splitlines()
    need(len(rows) == n+1, (n, len(rows)))
    return [I(*map(int, row.split())) for row in rows]


def certify(n):
    p, q, M = parameters(n)
    k, D = volume_bound(n, p, q)
    H, *B = partial(n, p, q, k, M)
    H = H + error(p**M, q**(M-1)*(q-p))
    # z' <= u/w. Successive tail majorants have ratio <= u*M / (w*(M-2*n)).
    u, w = p*D, q*(D-1)
    beta = n//2
    gap = w*(M-2*n)-u*M
    need(gap > 0 and M > 2*n, (n, gap))
    a = 3**n * M**n * comb(M+beta, beta)**2 * u**M * w*(M-2*n)
    b = n**n * w**M * gap
    B = [v + error(a, b*beta**j) for j, v in enumerate(B)]
    # Split off the short unknown shifts before evaluating Appell coefficients.
    short = I(0, S//D)
    E = exponential(-short, n)
    C = product(appell(log_ratio(n*n*q, p) - H, n), E)
    T = product(product(B, exponential(-H, n)), E)
    signs = "".join((T[j] - B[0]*C[j]).sign() for j in range(1, n))
    return p, q, M, k, signs


def main():
    print("n\tz\tM\tkappa\tsigns[r=1..n-1]", flush=True)
    count = 0
    for n in range(6, 126, 4):
        p, q, M, k, signs = certify(n)
        print(n, f"{p}/{q}", M, k, signs, sep="\t", flush=True)
        need(len(signs) == n-1 and "?" not in signs, (n, signs))
        count += len(signs)
    need(count == 1890, count)


if __name__ == "__main__":
    main()
