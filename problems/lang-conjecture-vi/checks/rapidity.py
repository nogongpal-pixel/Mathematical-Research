"""Lang VI pressure polynomials by direct inversion of the counting function.

Python 3.9+, standard library only. All coefficients are exact fractions.
"""

from fractions import Fraction as Q
from math import comb


def add_scaled(out, p, factor=1):
    """Sparse bivariate polynomials keyed by (degree in x, degree in t)."""
    for key, value in p.items():
        out[key] = out.get(key, 0) + factor*value


def product(a, b):
    out = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            idx = i+k, j+l
            out[idx] = out.get(idx, 0) + c*d
    return out


def mean(p):
    """Average a polynomial in x and t over x in [-1,1]."""
    out = {}
    for (i, j), c in p.items():
        if i % 2 == 0:
            out[0, j] = out.get((0, j), 0) + c/(i+1)
    return out


def polynomials(N=12):
    """Return rows P_n indexed by increasing powers of gamma.

    Set t=2/(gamma+2), W=pi^2/(gamma+2)^2. Store A[k,n]=[W^n]r(x)^k
    where r(x)=x+t sum_m (-1)^(m+1) W^m mean_y((r(x)-r(y))^(2m+1))/(2m+1)
    with m starting at 1. Odd moments vanish because r is odd in x.
    """
    A = {(0, 0): {(0, 0): Q(1)}, (1, 0): {(1, 0): Q(1)}}
    out = []
    for n in range(N+1):
        if n:
            A[0, n] = {}
            r = {}
            for m in range(1, n+1):
                k = 2*m+1
                c = Q((-1)**(m+1), k)
                for j in range(0, k, 2):
                    for i in range(n-m+1):
                        p = product(A[k-j, i], mean(A[j, n-m-i]))
                        add_scaled(r, p, c*comb(k, j))
            A[1, n] = {(a, b+1): v for (a, b), v in r.items()}
        for k in range(2, max(2*(N-n)+1, 2)+1):
            A[k, n] = {}
            for i in range(n+1):
                add_scaled(A[k, n], product(A[1, i], A[k-1, n-i]))
        # E_n(t)=3 mean(A[2,n]); the pressure row is
        # (gamma+2)^n ((n+1)E_n(t) + t E_n'(t)/2).
        p = [Q(0)]*max(1, n)
        for (_, j), v in mean(A[2, n]).items():
            if not (int(n > 0) <= j <= n):
                raise ArithmeticError('unexpected t degree')
            for l in range(n-j+1):
                p[l] += Q(3*(2*n+2+j)*2**(n-l), 2)*comb(n-j, l)*v
        out.append(p)
    return out


if __name__ == '__main__':
    for n, p in enumerate(polynomials()):
        print(n, ' '.join(map(str, p)))
