"""Independent audit of all finite Fourier-tail inequalities in DK 7.2.

Python 3.9 or later, standard library only. All comparisons use exact integers.
No data from the initial scripts, four-term recurrence, or floating-point bounds.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, lcm


@lru_cache(None)
def masses(n, m):
    # C_s = [z^s] (1+z)^n/(1-z)^(n+1)
    #     = sum_i 2^i choose(n,i) choose(s,i)
    # by writing (1+z)/(1-z) = 1 + 2z/(1-z).
    row = []
    for s in range(m+1):
        t = 1
        c = 1
        for i in range(min(s, n)):
            t = t * 2 * (s-i) * (n-i) // ((i+1)**2)
            c += t
        row.append(c)
    return row


def residuals(n, m):
    # b_n(z) = (1+z)^n/(1-z)^(n+1) exp(-2nz).
    # B_s = s! sum_{j=0}^s C_j (-2n)^(s-j)/(s-j)!.
    c = masses(n, m)
    powers = [(-2*n)**i for i in range(m+1)]
    fac = [factorial(i) for i in range(m+1)]
    out = []
    for s in range(m+1):
        b = sum((fac[s] // fac[k]) * powers[k] * c[s-k] for k in range(s+1))
        if b <= 0:
            raise ArithmeticError(("residual", n, s))
        out.append(b)
    return out


def weighted(m):
    n = max(m, 100)
    # L^3 = a/8, 21/(10 L) = p/b, for the two cutoffs.
    a, p, b = (1331, 21, 55) if m <= 12 else (216, 7, 10)
    den = 8 * lcm(8, b)**m * lcm(*range(1, m-2))
    # Construct D T_w by clearing one common denominator D at once.
    t = [7*n**3*den, 8*n**2*den, 13*n*den, 2*n*den]
    for w in range(4, m+1):
        d1, r1 = divmod(den, 8*b**w*(w-3))
        d2, r2 = divmod(den, 8**w*(w-3))
        if r1 or r2:
            raise ArithmeticError(("denominator", m, w))
        t.append(d1*a*p**w + d2*(1 << 14))
    coeffs = residuals(n, m)
    # V = sum_{w=0}^m choose(m,w) B_{m-w} T_w / (2n)^(m-w).
    # Use Horner's rule to find numerator of D (2n)^m V.
    v = 0
    for w in range(m, -1, -1):
        v = (2*n)*v + comb(m, w)*coeffs[m-w]*t[w]
    den *= (2*n)**m
    if not (0 <= v and m**3*v**2 < 4*den**2):
        raise ArithmeticError(("tail bound", m))
    return Fraction(m**3*v**2, den**2)


def verify():
    vals = {m: weighted(m) for m in range(7, 301)}
    print("Checked", len(vals), "strict inequalities m^3 V^2 < 4.")
    worst = max(vals, key=vals.get)
    print("Maximum at m =", worst)
    print("Maximum =", vals[worst])
    print("Margin 4 - max =", 4-vals[worst])
    for start, end in [(7, 12), (13, 99), (100, 300)]:
        w = max(range(start, end+1), key=vals.get)
        scaled = vals[w] * 10**8
        print(f"m = {start}..{end}, maximum at {w}, less than {(scaled.numerator // scaled.denominator)+1}/10^8")
    y = Fraction(5, 2)
    lower = Fraction(49,50) * (y**3/3 - y**5/40)
    if lower <= y:
        raise ArithmeticError("main term too small")
    print("Main integral lower bound =", lower, ", margin over 5/2 =", lower - y)
    print("PASS")


if __name__ == "__main__":
    verify()
