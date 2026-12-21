"""Compare the weight-four certificates and generated Lean inputs without editing them."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
FOUR = HERE.parents[1] / 'lean' / 'Four'


def run(script, *args, **kwargs):
    return subprocess.run([sys.executable, '-B', script, *args],
                          cwd=HERE, check=True, **kwargs)


def compare(label, actual, expected):
    if actual != expected:
        raise SystemExit(f'Mismatch in {label}')


def main():
    if not __debug__:
        raise SystemExit('Enable Python assertions for this check.')
    data = (HERE / 'w4cert.json').read_bytes()
    compare('w4cert.json', run('combinations.py', stdout=subprocess.PIPE).stdout, data)
    db = json.loads(data)
    used = {row for cert in db['combinations'] for row, _ in cert}
    compare('number of elementary inputs', len({i for i in used if i < 1132}), 254)
    compare('operator inputs', {i for i in used if i >= 1132}, {1132, 1133, 1134, 1136})
    projected = [[(i + 1, c) for i, c in row if i < 240] for row in db['targets']]
    compare('projected target coordinates', projected, [
        [(232, 4), (240, -2)],
        [(167, 36), (192, 4), (240, 2)],
        [(165, 72), (192, -40), (240, -32)],
    ])
    for script in ('lean', 'ordinary', 'points', 'color', 'rank'):
        run(f'export_{script}.py', '--check')
    with TemporaryDirectory() as tmp:
        for script in ('projection', 'projected_six'):
            run(f'export_{script}.py', tmp)
        for part in ('Rows', 'Data', 'SixData'):
            name = f'W4Independent{part}.lean'
            compare(name, (Path(tmp) / name).read_bytes(), (FOUR / name).read_bytes())
            print(f'Checked {name}')
    print('PASS. The generated Lean inputs agree with the weight-four calculation.')


if __name__ == '__main__':
    main()
