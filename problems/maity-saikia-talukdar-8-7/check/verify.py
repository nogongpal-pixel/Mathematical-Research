"""MST Conjecture 8.7. Exact coefficient verification in (Z/512Z)[[q]].

Usage: python3 verify.py [--compare other.bin]
Requires python-flint 0.9.0. Extra comparisons are bytewise, not by hash.
"""
from argparse import ArgumentParser
from array import array
from hashlib import sha256
from sys import byteorder
from math import isqrt
from flint import nmod_poly

MOD = 512
LIMIT = 21 * 688128
RESIDUES = (1365, 2373, 2877)
DIGEST = '8b9c931fb2de939cf9a988bf333a5fff0e5854d11c94b6a19bf2038e9e0124f8'

def euler(d):
    polynomial = nmod_poly([1], MOD)
    for j in range(1, isqrt(LIMIT // d) + 1):
        for sign in (-1, 1):
            k = d*j*(3*j + sign)//2
            if k <= LIMIT:
                polynomial[k] = (-1)**j
    return polynomial

def run(compare):
    denominator = (euler(1)*euler(2)).truncate(LIMIT+1)
    t = (euler(3)*denominator.inverse_series_trunc(LIMIT+1)).truncate(LIMIT+1)
    if [int(t[k]) for k in range(5)] != [1, 1, 3, 3, 8]:
        raise ArithmeticError('initial coefficients')
    for b in RESIDUES:
        indices = range(b, LIMIT+1, 3528)
        if len(indices) != 4096:
            raise ArithmeticError('bound')
        for n, k in enumerate(indices):
            if int(t[k]) != 0:
                raise ArithmeticError((b, n, k, t[k]))
        print('PASS', b, 'terms', len(indices), 'last index', indices[-1])
    digest = sha256()
    for a in range(0, LIMIT+1, 50000):
        batch = array('H', (int(t[i]) for i in range(a, min(a+50000, LIMIT+1))))
        if batch.itemsize != 2:
            raise RuntimeError('expected 16-bit unsigned short')
        if byteorder != 'little':
            batch.byteswap()
        block = batch.tobytes()
        if compare is not None and block != compare.read(len(block)):
            raise ArithmeticError(f'coefficient mismatch in block starting at {a}')
        digest.update(block)
    if compare is not None:
        if compare.read(1):
            raise ArithmeticError('excess coefficients')
        print('PASS bytewise comparison of', LIMIT+1, 'residues')
    print('SHA256', digest.hexdigest())
    if digest.hexdigest() != DIGEST:
        raise ArithmeticError('regression digest mismatch')

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--compare', metavar='FILE')
    args = parser.parse_args()
    if args.compare is None:
        run(None)
    else:
        with open(args.compare, 'rb') as f:
            run(f)
