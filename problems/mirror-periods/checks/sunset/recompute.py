#!/usr/bin/env python3
"""Model ID: GPT-6 (exact ID unavailable).
Independent generating-function calculation of the derivative enclosures.
Requires python-flint 0.9.0 (FLINT 3.6.0).
"""
from flint import arb, arb_series, ctx
from math import factorial, comb
import sys


def parameters(n):
    for end, p, q, M in [(6,9,10,1400),(10,3,4,600),(14,2,3,560),
                         (22,3,5,27*n),(42,1,2,20*n),(58,9,20,17*n),
                         (122,2,5,15*n)]:
        if n<=end:
            return arb(p)/q,M
    raise ValueError(n)


def ambient(n,M):
    # Direct multinomial convolution, with no use of the transfer equations.
    ctx.cap=M
    F,G,w=[arb(1)],[arb(0)],[arb(1)]
    harm=arb(0)
    for m in range(1,M):
        harm+=arb(1)/m
        F.append(F[-1]/(m*m))
        G.append(F[-1]*harm)
        w.append(w[-1]*(m*m)/(n*n))
    f=arb_series(F)
    g=arb_series(G)
    powers=[arb_series([1])]
    for i in range(1,n+1):
        powers.append(f*powers[-1])
    b=arb_series([1])
    columns=[]
    for i in range(n):
        a=((-2)**i)*arb(1)/factorial(i)
        columns.append((powers.pop()*b)*a)
        b*=g
    ctx.cap=n
    prod=arb_series([1])
    for m in range(M):
        if m:
            prod*=arb_series([1, arb(2)/m, arb(1)/(m*m)])
        yield prod * arb_series([a[m]*w[m] for a in columns])


def signs(n):
    ctx.prec=128+10*n
    z,M=parameters(n)
    t=-z.log()
    d=n-1
    pi=arb.pi()
    # Ellipsoid volume at the upper endpoint. No dyadic shift rounding.
    half=arb(d)/2
    delta=((arb(n)**n).sqrt() * (pi*(1/z-1))**half /
           ((half+1).gamma()*(2*pi)**(n-2))).upper()
    assert 0<delta<t
    shift=arb(0).union(delta)
    Z=z*delta.exp()
    seg=z.union(Z)
    H=arb(0)
    B=None
    for m,row in enumerate(ambient(n,M)):
        if m:
            H+=row[0]*z**m/m
            B+=row*seg**m
        else:
            B=row
    H+=arb(0,(z**M/M/(1-z)).upper())
    b=n//2
    rate=Z*(1+arb(1)/M)**n*(1+arb(b)/(M+1))**2
    assert rate<1 and M>=n
    first=(arb(n).exp()*(arb(M)/n)**n*comb(M+b,b)**2*Z**M)
    B+=arb_series([arb(0,(first/(1-rate)/b**j).upper()) for j in range(n)])
    h=arb_series([0,1])
    L=(((2*arb(n).log()+t-H-2*arb.const_euler())*h).exp()
       *(1+h).rgamma()**2)
    E=(-shift*h).exp()
    J=B*(-H*h).exp()*E-B[0]*L*E
    return ''.join('+' if J[j]>0 else '-' if J[j]<0 else '?' for j in range(1,n))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    for n in range(6,126,4):
        row=signs(n)
        print(n,row,sep="\t",flush=True)
        assert len(row)==n-1 and "?" not in row
