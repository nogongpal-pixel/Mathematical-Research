"""Model ID: GPT-6 (exact ID unavailable).

Rational independent checks for the interval certificate review.
"""
from fractions import Fraction as R
from math import factorial
import runpy

assert __debug__
c = runpy.run_path("certificate.py")


def compositions(m, n):
    if n == 1:
        yield (m,)
        return
    for a in range(m+1):
        for tail in compositions(m-a, n-1):
            yield (a,)+tail


def times(f,g,n):
    out = [R(0)]*n
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            if i+j < n:
                out[i+j] += x*y
    return out


def direct(m,n):
    # Symmetrize the square-free exponential of a fixed composition
    # by dividing each elementary coefficient by n!/(n-j)!.
    ans=[R(0)]*n
    H=[sum((R(1,i) for i in range(1,a+1)), R(0)) for a in range(m+1)]
    for d in compositions(m,n):
        u=[R(1)]
        t=factorial(m)
        for a in d:
            t//=factorial(a)
            u=times(u, [1,-2*H[a]], n)
        for j in range(n):
            ans[j]+=R(factorial(n-j)*t*t,factorial(n)*n**(2*m))*u[j]
    for i in range(1,m+1):
        ans=times(ans,[1,R(2,i),R(1,i*i)],n)
    return ans


def test(n,M):
    p,q,_=c['parameters'](n)
    k,D=c['volume_bound'](n,p,q)
    r=c['partial'](n,p,q,k,M)
    B=[direct(m,n) for m in range(M)]
    z=R(p,q)
    H=sum(B[m][0]*z**m/m for m in range(1,M))
    for i in range(3):
        w=z*(1+R(i,2*(D-1)))
        expected=[H]+[sum(B[m][j]*w**m for m in range(M)) for j in range(n)]
        for x,j in zip(r,expected,strict=True):
            assert x.a<=c['S']*j<=x.b
    print("ambient direct",n,M,"passed")


def log2(x):
    assert 1 <= x <= 2
    r=(x-1)/(x+1)
    b=2*sum(r**(2*k+1)/(2*k+1) for k in range(32))
    return b,b+2*r**65/(65*(1-r*r))


def log(x):
    if x<1:
        a,b=log(1/x)
        return -b,-a
    n=0
    while x>2:
        x/=2
        n+=1
    a,b=log2(R(2))
    l,h=log2(x)
    return l+n*a,h+n*b


def exp_hi(x):
    assert 0<=x<5
    return sum(x**i/factorial(i) for i in range(32)) + x**32/factorial(32)/(1-x/33)


def exp_lo(x):
    return sum(x**i/factorial(i) for i in range(32))


def constants():
    H=sum(R(1,k) for k in range(1,3001))
    assert R(577,1000)<H-log(R(3001))[1]<H-log(R(3000))[0]<R(578,1000)
    g0,g1=R(577,1000),R(578,1000)
    pi0,pi1=R(314,100),R(3142,1000)
    a=R(23,100)
    b=a*a/4
    assert (-log(a/2)[0]-g0+b)*exp_hi(b)<R(1621,1000)
    y=a*exp_hi(R(925,1000))
    assert 9*pi1**4*y<625
    assert R(1621,1000)*exp_hi(y)/pi0<R(925,1000)
    n=126
    assert 625*n*R(925,1000)**(2*n) < R(2,100)**2
    assert R(n+1,n)*R(925,1000)**2 < 1
    assert -log(1-1/exp_lo(R(185,100)))[0]/n < R(1,100)
    for N,d in [(125,R(225,100)),(49,R(56,10))]:
        assert d+2*log(1+N/d)[1]+2*g1 < 2*log(R(n))[0]+R(182,100)
    # Large r, target upper < 0.60r < 0.61r < lower.
    p=R(182,100)-R(2,3)
    l0=-log(1-1/exp_lo(p/2))[0]
    assert l0<R(83,100)
    assert R(1,100)+(R(2,3)+R(2,50))*l0<R(6,10)
    assert 1+log(R(3,4))[0]-(1+log(R(50))[1])/50>R(61,100)
    # Small r, upper < 1.365r < 1.37r < lower.
    p=R(182,100)-R(49,126)
    l1=-log(1-1/exp_lo(p/2))[0]
    assert l1<R(675,1000)
    assert R(15,1000)+2*l1<R(1365,1000)
    assert log(R(56,10))[0]-log(R(2))[1]/2>R(137,100)
    print("large-dimension constants passed")


if __name__ == '__main__':
    constants()
    test(6,7)
    test(10,5)
    print("n=6 production parameters",c["certify"](6))
