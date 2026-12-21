"""Exact arithmetic for the Fourier tail bound in the Dousse--Kim 7.2 proof.

Run with Python >= 3.8. No third-party packages are required.
"""

from fractions import Fraction as Q
from math import comb


def residual(s_max, n):
    """B[s] is s! times the z^s coefficient of b_n in the proof."""
    b = [1, 1, 2]
    for s in range(3, s_max + 1):
        b.append(b[s - 1] + (s - 1) ** 2 * b[s - 2]
                 + 2 * n * (s - 1) * (s - 2) * b[s - 3])
    return b


def upper_bounds(m, n):
    """Upper bounds T_w(n) for w = 0,...,m."""
    ell = Q(11, 2) if m <= 12 else Q(3)
    t = [7 * n ** 3, 8 * n ** 2, 13 * n, 2 * n]
    for w in range(4, m + 1):
        t.append((ell ** 3 * (Q(21, 10) / ell) ** w
                  + 16384 * Q(1, 8) ** w) / (w - 3))
    return t


def squared_bound(m):
    n = max(100, m)
    b = residual(m, n)
    t = upper_bounds(m, n)
    v = sum(Q(t[w]) * comb(m, w) * b[m - w] / (2 * n) ** (m - w)
            for w in range(m + 1))
    return m ** 3 * v ** 2


if __name__ == "__main__":
    values = {m: squared_bound(m) for m in range(7, 301)}
    worst = max(values, key=values.get)
    if values[worst] >= 4:
        raise ArithmeticError(f"Bound failed for m={worst}")
    print(f"Verified m^3 V^2 < 4 for all {len(values)} cases. Maximum at m={worst}.")
