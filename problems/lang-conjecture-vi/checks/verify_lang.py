"""Compare three derivations with Lang, SciPost Phys. 7, 055 (2019), (31),(33)."""

from fractions import Fraction as Q
import fredholm
import rapidity
import pressure

expected = [
    '1',
    '16/3',
    '608/45 -48/5',
    '22336/945 -256/5 768/35',
    '182784/4725 -822272/5775 88064/525 -512/9',
    '4698112/93555 -1200128/3465 429056/693 -27877376/51975 12288/77',
]


def main():
    rows = pressure.polynomials(12)
    if rows != fredholm.polynomials(12):
        raise ArithmeticError("pressure and energy computations disagree")
    if rows != rapidity.polynomials(12):
        raise ArithmeticError('independent computations disagree')
    if rows[:6] != [list(map(Q, row.split())) for row in expected]:
        raise ArithmeticError('disagreement with (31)')
    bad = []
    for n, p in enumerate(rows):
        if n and p[-1] != Q(3*(-4)**(n+1), (2*n+1)*(n+2)):
            raise ArithmeticError('disagreement with (33)')
        for j, c in enumerate(p):
            if type(c) is not Q:
                raise TypeError('non-rational coefficient')
            if (-1)**j*c <= 0:
                bad.append((n, j))
    if bad != [(12, 0)]:
        raise ArithmeticError('unexpected sign table')
    print('All three exact methods agree for n = 0,...,12.')
    print('Matched (31) through n = 5 and (33) through n = 12.')
    print('The first violation of alternation occurs at n = 12.')
    print("P_12(0) =", 2**12 * pressure.coefficient(*pressure.moments(1, 12), 12))
    print("P_12'(0) =", rows[12][1])
    for n, p in enumerate(rows):
        print("P_"+str(n)+" in ascending order:", *p)


if __name__ == '__main__':
    main()
