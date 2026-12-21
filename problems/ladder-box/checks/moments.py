"""Exact sorted-binomial averaging using eq. (4) of ladder.tex.

The indicator variables d, e represent h=0 and h=1. The symbols n and T
are left formal, with T standing for binom(2*n,n)/4**n.
"""
import sympy as sp

n, T, d, e, h, s = sp.symbols("n T d e h s")
k, p = (n+s-h)/2, (n+s+h)/2
l, r = n-k, n-p


def av(polynomial):
    """Integrate powers of S conditional on h, then integrate h."""
    result = 0
    moments = [1, n*T, n/2, n**2*T]
    for (zero, one, power), coeff in sp.Poly(polynomial, d, e, s).terms():
        if (zero and one) or power % 2:
            continue
        if power > 2:
            raise ValueError("Missing higher conditional moment of S")
        if power == 2:
            coeff = coeff*(n**2-h**2)/(2*n-1)
        if zero:
            result += coeff.subs(h, 0)*T
        elif one:
            result += coeff.subs(h, 1)*2*n*T/(n+1)
        else:
            result += sum(c*moments[i] for (i,), c in sp.Poly(coeff, h).terms())
    return sp.cancel(result)


def s2(t):
    return t*(t+1)*(2*t+1)/6


def s11(t):
    return t*(t+1)*(t+2)/3


B = 2*k-n
X, Y = k*(1+d), l*(1-d)
Z = p*(1-d) + r*(1+d)
W = (l*(l-1) - r*(r+1))/2 + r*d
X2, Y2 = k*X, l*Y
Z2 = p*p*(1-d) + r*r*(1+d)
W2 = s2(l-1) - s2(r) + r*r*d
F1 = k*(k-1)*(1+d)
F2 = p*(p-1)*e
F3 = k*k*d
F4 = k*l*(1-d)
F5 = l*p*e
F6 = l*(l-1)*(1-d-e)
F7 = (s11(l-2) - s11(r))*(1-d-e)
F8 = p*(p-1)*(1-d-e) + l*(l-1)*e + r*(r-1)*(1+d)
F9 = p*(r+1)*(1-d-e)
F10 = r*r*d
F11 = r*r*(1-d)
F12 = s2(r-1)
