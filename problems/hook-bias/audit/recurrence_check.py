"""Independent Ferrers-cell and signed recursion counts. Standard Python 3."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

def test(M, S, N=60, T=15):
    allowed = [j for j in range(1, N+1) if j % M in S]
    p = Counter()
    actual = Counter()
    def walk(n, x):
        p[n] += 1
        for i, w in enumerate(x):
            for col in range(1, w+1):
                hook = 1+w-col+sum(y>=col for y in x[i+1:])
                actual[n, hook] += 1
        for k in allowed:
            if n+k > N or (x and k>x[-1]):
                break
            walk(n+k, x+(k,))
    walk(0, ())
    @lru_cache(None)
    def row(n, k, js, h):
        if not h or n < k:
            return 0
        if not js:
            return p[n-h*k]
        j = js[-1]
        return row(n,k,js[:-1],h)-row(n-j,k,js[:-1],h)+row(n-j,k,js,h-1)
    for t in range(1, T+1):
        C = Q()
        pred = Counter()
        for s in S:
            for a in range(t):
                I = [u for u in range(1,a+1) if (s-u)%M in S]
                C += Q(1, M*(t-a+len(I)))
                for k in range(a+1+(s-a-1)%M,N+1,M):
                    js = tuple(k-u for u in I)
                    for n in range(k,N+1):
                        pred[n] += row(n,k,js,t-a)
        assert all(pred[n] == actual[n,t] for n in range(N+1))
        if t >= 3:
            assert C >= (Q(1,2) if M == 5 else Q(9,19))
        if M == 8 and t == 7:
            assert C == Q(135,224)
        print('M', M, 't', t, 'C', C, 'verified through n', N)
    row.cache_clear()

def W(h,d,l):
    return Q(prod(range(h,h+d)),prod(range(h+l,h+l+d+1))) if h else Q()

if __name__ == '__main__':
    for h in range(1,16):
        for d in range(18):
            for l in range(12):
                assert W(h,d+1,l) == W(h,d,l)-W(h,d,l+1)+W(h-1,d+1,l+1)
    print('3240 rising-factorial recurrence checks passed')
    test(5, {1,4})
    test(8, {1,5,6})
