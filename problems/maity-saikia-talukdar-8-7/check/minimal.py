from math import isqrt
from flint import nmod_poly

B = (1365, 2373, 2877)
L = 3528 * 4079 + max(B)

def f(d):
    p = nmod_poly([1], 512)
    for j in range(1, isqrt(L // d) + 1):
        for s in (-1, 1):
            k = d * j * (3*j + s) // 2
            if k <= L:
                p[k] = (-1)**j
    return p

D = (f(1) * f(2)).truncate(L+1)
T = (f(3) * D.inverse_series_trunc(L+1)).truncate(L+1)
for b in B:
    print(b, max(int(T[3528*n+b]) for n in range(4080)))
