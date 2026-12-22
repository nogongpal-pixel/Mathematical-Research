"""Lang VI, directly from the two integral equations. Standard library only.

The normalized variable v=2/(gamma+2) can be treated as an indeterminate.
At v=1 the calculation gives the constant term without interpolation.
No coupling is set to zero in the physical integral equations.
"""

from fractions import Fraction as Q
from math import comb


def moments(v, N):
    """g[n][j]=[z^n]<x^(2j) phi>, f[n][j]=[z^n]<x^(2j+1) F>."""
    v = Q(v)
    g = [[Q(1, 2*j+1) for j in range(N+1)]]
    f = [[Q(1, 2*j+3) for j in range(N+1)]]
    for n in range(1, N+1):
        g.append([])
        f.append([])
        for j in range(N-n+1):
            even = sum(
                (-1)**i * comb(2*i, 2*l) * g[n-i][i-l] / (2*j+2*l+1)
                for i in range(1, n+1) for l in range(i+1)
            )
            odd = sum(
                (-1)**(i+1) * comb(2*i, 2*l+1) * f[n-i][i-l-1] / (2*j+2*l+3)
                for i in range(1, n+1) for l in range(i)
            )
            g[n].append(v*even - sum(g[i][0]*g[n-i][j] for i in range(1, n)))
            f[n].append(v*odd - sum(g[i][0]*f[n-i][j] for i in range(1, n)))
    return [r[0] for r in g], [r[0] for r in f]


def coefficient(B, C, n):
    """Extract [u^n] 3C/B^3 with u=zB^2 by formal Lagrange inversion."""
    m = 2*n + 3
    b = [Q(1)]  # coefficients of B^(-m)
    for k in range(1, n+1):
        b.append(-sum((k+(m-1)*i)*B[i]*b[k-i] for i in range(1, k+1))/k)
    return Q(3, m)*sum((3+2*i)*C[i]*b[n-i] for i in range(n+1))


def interpolate(samples):
    """Newton differences at v=0,1,...; return ordinary coefficients."""
    out = [Q(0)]*len(samples)
    basis = [Q(1)]
    for j in range(len(samples)):
        for i, c in enumerate(basis):
            out[i] += samples[0]*c
        samples = [b-a for a, b in zip(samples, samples[1:])]
        basis = [(a-j*b)/(j+1) for a, b in zip([0]+basis, basis+[0])]
    return out


def polynomials(N=12):
    """Return ascending gamma coefficients from h^n Q_n(2/h), h=gamma+2."""
    data = [moments(v, N) for v in range(N+1)]
    rows = []
    for n in range(N+1):
        q = interpolate([coefficient(B, C, n) for B, C in data[:n+1]])
        if n and q[0]:
            raise ArithmeticError('unexpected constant in Q_n')
        p = [sum(q[j]*comb(n-j, k)*2**(n-k) for j in range(n-k+1))
             for k in range(max(1, n))]
        if p[0] != 2**n * sum(q):
            raise ArithmeticError('constant mismatch')
        rows.append(p)
    return rows


if __name__ == '__main__':
    print('P_12(0) =', 2**12 * coefficient(*moments(1, 12), 12))
