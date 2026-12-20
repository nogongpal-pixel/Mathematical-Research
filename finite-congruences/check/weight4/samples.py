"""Direct finite sums for a separate check of signs, labels, and endpoints.
Model ID: GPT-6 (exact ID unavailable).
"""
from functools import lru_cache
from math import isqrt, prod

from relations import ordinary_rows, new_rows


def test(p, rows):
    # s(w,r)[k] is the value with all indices at most k.
    @lru_cache(maxsize=None)
    def s(w, r):
        if not w:
            return [1]*p
        old = s(w[:-1], r[:-1])
        answer = [0]
        v = 0
        for k in range(1, p):
            if (-p*k) % 4 == r[-1]:
                v = (v + old[k-1]*pow(k, -w[-1], p)) % p
            answer.append(v)
        return answer

    def H(w, *labels):
        return s(w, labels)[-1]

    A = ((pow(2, p-1, p*p)-1)//p)*pow(4, -1, p) % p
    B = H((2,), 1)
    C = (H((3,), 3)-H((3,), 1))*pow(2, -1, p) % p
    D = H((4,), 1)
    omega = H((1, 3), 0, 0)
    psi = H((1, 1, 2), 0, 0, 0)
    assert (4*H((1, 3), 2, 0) - 2*omega + D) % p == 0
    assert (36*H((1, 1, 2), 1, 2, 1) + 4*psi + 2*omega - 2*D + B*B) % p == 0
    assert (72*H((1, 1, 2), 1, 2, 3) - 40*psi - 32*omega - D - 10*B*B) % p == 0

    def value(column):
        prefix, w, r = column
        if prefix == 'M':
            return prod((0, A, B, C, D)[k] for k in w)
        multiplier = {'': 1, 'A': A, 'B': B, 'AA': A*A}[prefix]
        return multiplier*s(w, r)[-1]

    for n, row in enumerate(rows):
        assert sum(value(k)*v for k, v in row) % p == 0, (p, n)
    s.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without optimization to enable exact checks')
    equations = list(ordinary_rows()) + list(new_rows())
    primes = [n for n in range(7, 501) if all(n % k for k in range(2, isqrt(n)+1))]
    for prime in primes:
        test(prime, equations)
    print('PASS. All three conclusions and', len(equations), 'rows at all',
          len(primes), 'primes from 7 to 500.')
