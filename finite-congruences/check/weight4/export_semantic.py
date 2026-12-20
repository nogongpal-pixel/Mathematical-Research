"""Check every column of Four.WeightFour.evalVec against the Python column keys.

From lean/, with Python 3.9+ and the project dependencies installed:
    lake build Four.WeightFour
    python3 ../check/weight4/export_semantic.py --check

Without --check, print the generated Lean tests. Each proof is by
definitional equality for arbitrary prime p. This checks the column map
independently of the base-four decoding used in the Lean definition.
"""
from pathlib import Path
import subprocess
import sys

from check import columns, priority


def expression(key):
    prefix, weights, residues = key
    if prefix == 'M':
        return {(1, 1, 1, 1): 'A p ^ 4', (1, 1, 2): 'A p ^ 2 * B p',
                (2, 2): 'B p ^ 2', (1, 3): 'A p * C p', (4,): 'D p'}[weights]
    multiplier = {'': '', 'A': 'A p * ', 'AA': 'A p ^ 2 * ', 'B': 'B p * '}[prefix]
    args = ' '.join(map(str, weights + residues))
    return f'{multiplier}H{len(weights)} p {args}'


def tests():
    keys = sorted(columns(), key=priority, reverse=True)
    if len(keys) != 373 or len(set(keys)) != 373:
        raise ValueError('Expected 373 distinct column keys')
    yield 'import Four.WeightFour'
    yield 'open Four.WeightFour'
    yield 'variable (p : ℕ) [Fact p.Prime]'
    for i, key in enumerate(keys, 1):
        yield f'example : evalVec p {i} = {expression(key)} := rfl'


if __name__ == '__main__':
    data = '\n'.join(tests()) + '\n'
    if sys.argv[1:] == ['--check']:
        lean_dir = Path(__file__).resolve().parents[2] / 'lean'
        subprocess.run(['lake', 'env', 'lean', '--stdin'], input=data.encode(),
                       cwd=lean_dir, check=True)
        print('Lean checked all 373 columns against the original Python keys.')
    elif len(sys.argv) == 1:
        sys.stdout.write(data)
    else:
        raise SystemExit('Usage: export_semantic.py [--check]')
