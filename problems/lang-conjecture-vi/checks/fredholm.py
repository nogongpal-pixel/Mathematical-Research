"""Lang VI pressure polynomials by Fredholm moments and series inversion.

Python 3.9+, standard library only.  All polynomial coefficients are rational.
Run directly or import polynomials() for a comparison with the rapidity method.
"""

from fractions import Fraction as Q
from math import comb


def moments(N):
    """Return F-1 and (3+D)M truncated to z^(2N).

    Use normalized Lebesgue measure on [-1,1]. Set z=1/alpha, a=2z/pi.
    If Kf(x)=mean_y(f(y)/(1+z^2(x-y)^2)), then
      phi=1+a(K-mean)phi, F=mean(phi), M=mean(x^2 phi),
      D=z*d/dz+a*d/da.
    Keys (n,j) refer to the monomials (-z^2)^n a^j.
    """
    F, H = {}, {(0, 0): Q(1)}
    # mu[n,j][l] = coefficient of mean(x^(2l)*phi).
    mu = {(0, 0): [Q(1, 2*l+1) for l in range(N+1)]}
    for n in range(1, N+1):
        for j in range(1, n+1):
            coeff = [Q(0)]*(n+1)
            for r in range(1, n-j+2):
                prev = mu.get((n-r, j-1))
                if prev is None:
                    continue
                for i in range(r+1):
                    coeff[i] += comb(2*r, 2*i) * prev[r-i]
            mu[n, j] = [
                sum(c / (2*i+2*l+1) for i, c in enumerate(coeff))
                for l in range(max(N-n+1, 2))
            ]
            F[n, j] = mu[n, j][0]
            H[n, j] = (3+2*n+j)*mu[n, j][1]
    return F, H


def product(a, b, N):
    """Product modulo z^(2N+2)."""
    out = {}
    for (i, j), x in a.items():
        for (r, s), y in b.items():
            if i+r <= N:
                idx = i+r, j+s
                out[idx] = out.get(idx, 0) + x*y
    return out


def polynomials(N=12):
    """Return the Lang polynomials by increasing n and increasing gamma powers.

    Write u=zF=pi/(gamma+2). The normalized energy is 3M/F^3.
    At total degree k=2n+j, Lagrange inversion gives the coefficient
    3/(k+3) times [z^(2n) a^j] ((3+D)M) F^(-k-3).
    The pressure operator contributes (k+2)/2, and a=2z/pi
    contributes a factor 2^j after stripping pi^(2n).
    """
    G, H = moments(N)
    values = {}
    for d in range(N+1):
        # H currently equals ((3+D)M)(F-1)^d.
        for (n, j), x in H.items():
            k = 2*n+j
            factor = (-1)**(n+d) * comb(k+2+d, d)
            values[n, j] = values.get((n, j), 0) + factor*x
        if d < N:
            H = product(H, G, N)
    out = [[Q(0)]*max(n, 1) for n in range(N+1)]
    for (n, j), x in values.items():
        k = 2*n+j
        factor = Q(3*(k+2)*2**j, 2*(k+3))
        for l in range(n-j+1):
            out[n][l] += factor*x*comb(n-j, l)*2**(n-j-l)
    return out


if __name__ == '__main__':
    for n, p in enumerate(polynomials()):
        print(n, ' '.join(map(str, p)))
