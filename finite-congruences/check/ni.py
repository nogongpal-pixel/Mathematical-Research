from sympy import Poly, ZZ, symbols, cyclotomic_poly
from fractions import Fraction as Rat
from math import prod
from functools import lru_cache
q=symbols('q')
def trial(n):
    m=(n-1)//2
    f=Poly(cyclotomic_poly(n,q)**2,q,domain=ZZ)
    one=Poly(1,q,domain=ZZ)
    def mul(*args):
        z=one
        for a in args:z=(z*a).rem(f)
        return z
    @lru_cache(None)
    def power(e): return Poly(q**e,q,domain=ZZ).rem(f)
    @lru_cache(None)
    def P(first,length,step=2,sign=1):
        if length==0:return one
        return mul(P(first,length-1,step,sign),one-sign*power(first+step*(length-1)))
    @lru_cache(None)
    def lift(i):return mul(P(2+2*i,m-i),P(2+2*i,m-i))
    @lru_cache(None)
    def a(i):return mul(P(1,i),lift(i),power(2*i))
    @lru_cache(None)
    def b(j):return mul(a(j),P(1,j,2,-1),P(2+2*j,m-j,2,-1))
    den=mul(*([P(2,m)]*4),P(2,m,2,-1))
    num=sum((mul(P(1,i+j),a(i),b(j)) for i in range(m+1) for j in range(m+1)),0*one).rem(f)
    if m%2:assert num.is_zero
    else:
        u=P(2,m//2,4);v=P(4,m//2,4)
        assert mul(num,v,v)==mul(den,power(m*(m+2)),u,u)
    print('n=',n,'direct polynomial mod cyclotomic squared PASS', flush=True)
for n in range(3,52,2):trial(n)
