"""Evaluate the increasing double sums directly, with prefix sums."""
from sympy import primerange
ps = [p for p in primerange(7, 5001) if p % 4 == 3]
for p in ps:
    x00 = x01 = a = b = 0
    c = [0]*4
    for j in range(1, p):
        y = pow(j, -1, p)
        c[j % 4] += y**3
        if j % 4 == 0:
            x00 += a*y*y
            a += y
        if j % 4 == 1:
            x01 += a*y*y
            b += y*y
    q = (pow(2, p-1, p*p)-1)//p
    t = 12*x01 + 4*x00 + 9*q*b
    if p > 7:
        assert (7*t-132*c[1])%p == 0
    assert (t-66*(c[3]-c[1]))%p == 0
print("PASS. Weight three including the regular formula at p = 7,",len(ps),"primes through 5000.")
