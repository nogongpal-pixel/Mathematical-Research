"""Directly check the three binomial sums. No WZ identity or lift is used."""
from sympy import bernoulli, primerange


def central(n, p, modulus):
    # Compute C(2k,k) by its first-order recurrence. Track the p-part
    # separately so all modular inversions are applied to units.
    value, v = 1, 0
    for k in range(n):
        yield value * pow(p, v, modulus) % modulus
        a, b = 4*k+2, k+1
        while a % p == 0:
            a //= p
            v += 1
        while b % p == 0:
            b //= p
            v -= 1
        assert v >= 0
        value = value * a * pow(b, -1, modulus) % modulus


def trial(p, r):
    n = p**r
    modulus = n**2 * p**4
    ratios = [pow(d, -1, modulus) for d in (-4096, -2**20, 2**16)]
    factors = [1]*3
    sums = [0]*3
    it = central(2*n, p, modulus)
    for k, b in enumerate(central(n, p, modulus)):
        b2 = next(it)
        next(it)
        terms = ((20*k*k+8*k+1)*b**5, (820*k*k+180*k+13)*b**5,
                 (120*k*k+34*k+3)*b**4*b2)
        for i, term in enumerate(terms):
            sums[i] = (sums[i] + factors[i]*term) % modulus
            factors[i] = factors[i]*ratios[i] % modulus
    B = bernoulli(p-3)
    t = 7 * int(B.p) * pow(6*int(B.q), -1, p) * p**3
    for value, rhs in zip(sums, (1-t, 13-t, 3+3*t)):
        assert (value - n*n*rhs) % modulus == 0, (p, r, value, rhs)


if __name__ == '__main__':
    pairs = [(p, r) for p in primerange(7, 102) for r in range(1, 7) if p**r <= 140000]
    for p, r in pairs:
        trial(p, r)
    print("PASS. All three original binomial sums for", len(pairs),
          "pairs with 7 <= p <= 101, 1 <= r <= 6 and p^r <= 140000.")
