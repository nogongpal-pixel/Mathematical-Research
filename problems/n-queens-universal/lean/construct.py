"""Construct and directly check both boards. Example: python3 construct.py 17."""
import argparse
import json
from generate import SEEDS, block_seed, cap, verify


def parameters(k):
    if k < 4:
        raise ValueError("k must be at least 4")
    if k < 160:
        b = block_seed(k)
        if b is None:
            return None
        h = (k-b-1)//2
    else:
        t = 4*(k-1)//9
        h = t-1 if t%3 == 1 else t
        b = k-2*h-1
    n = 2*h+1
    if not (4 <= b < k and b <= h <= 4*b and n%3 and k == b+n and 4*b+3*n <= cap(k)):
        raise ArithmeticError((k,b,h))
    return b,h


def matching(k):
    step = parameters(k)
    if step is None:
        ps = list(SEEDS[k])
    else:
        b,h = step
        ps = list(SEEDS[b]) if k < 160 else matching(b)
        if max(i+j for i,j in ps) > h:
            raise ArithmeticError("Inner sums exceed h")
        n = 2*h+1
        ps.extend((2*b+1+t, 2*b+n+1+(2*t%n)) for t in range(n))
    verify(k,ps)
    return ps


def columns(k, pairs):
    """Clockwise quarter-turn orbits, with coordinates numbered from 1."""
    n = 4*k
    cols = [0]*n
    for i,j in pairs:
        r,c = 2*k+i, 2*k+j
        for _ in range(4):
            if cols[r-1]:
                raise ArithmeticError("Repeated row")
            cols[r-1] = c
            r,c = c,n+1-r
    return cols


def insert(cols):
    m = len(cols)//2
    ans = [c+(c>m) for c in cols]
    return ans[:m]+[m+1]+ans[m:]


def direct_check(cols):
    """Verify both diagonal families on the actual board, independently of the matching test."""
    n = len(cols)
    if set(cols) != set(range(1,n+1)):
        raise ArithmeticError("Column bounds or duplicates")
    if not all(cols[c-1] == n+1-r for r,c in enumerate(cols,1)):
        raise ArithmeticError("Not invariant under a quarter turn")
    for s in (1,-1):
        if len({r+s*c for r,c in enumerate(cols,1)}) != n:
            raise ArithmeticError("Diagonal attack")


def solve(k):
    ps = matching(k)
    before = columns(k,ps)
    after = insert(before)
    direct_check(before)
    direct_check(after)
    return {'k': k, 'pairs': ps, 'before': before, 'after': after}


def check_examples():
    for k in range(4,650):
        solve(k)
    for k in (1000,5000,10000):
        solve(k)
    for n, a in [(12,[5,3,11,6,12,9,4,1,7,2,10,8]),
                 (13,[3,8,13,5,10,2,7,12,4,9,1,6,11])]:
        if len(a) != n:
            raise ArithmeticError("Bad input")
        direct_check(a)
    print("Board checks passed for k = 4...649, 1000, 5000, 10000 and separate boards 12, 13.")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('k', nargs='?', type=int, help='construct orders 4k and 4k+1')
    p.add_argument('--check', action='store_true', help='run direct tests')
    args = p.parse_args()
    if args.check:
        check_examples()
    if args.k is not None:
        if args.k < 4:
            p.error('k must be at least 4')
        print(json.dumps(solve(args.k)))
    elif not args.check:
        p.print_help()
