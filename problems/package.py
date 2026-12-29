"""Rebuild one or all portable archives with Python 3.10+.

    python3 problems/package.py [--check] [problem-name ...]

The manuscripts, replay logs and compiled PDFs are inputs. Repackaging
does not run Lean or typeset the paper.
"""
import argparse
import hashlib
import re
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FINITE = ROOT / 'finite-congruences'
SUPPLEMENTS = {
    'jha-equation-9': ['secondary/README.md', 'secondary/verify_from_source.py',
                       'secondary/checked.log'],
    'ni-3-1': ['check/ni.py'],
    'jha-weight-three': ['check/weight3.py', 'check/singer_jha.py', 'check/export_singer.py'],
    'jha-weight-four': ['check/weight4/' + f for f in (
        'README.md', 'check.py', 'checked.txt', 'combinations.py', 'relations.py',
        'samples.py', 'w4cert.json', 'export_lean.py', 'export_semantic.py',
        'check_generated.py', 'export_ordinary.py', 'export_points.py', 'export_color.py',
        'export_projection.py', 'export_projected_six.py', 'export_rank.py')],
    'jha-prime-powers': ['check/towers.py'],
    'guo-schlosser-fourth-power': ['check/termination.py', 'check/roots.py'],
}


def hashes(data):
    return ''.join(f'{hashlib.sha256(body).hexdigest()}  {name}\n'
                   for name, body in sorted(data.items())).encode()


def read(path):
    if path.is_symlink() or not path.resolve().is_relative_to(ROOT):
        raise ValueError(f'Unexpected source path {path}')
    return path.read_bytes()


def contents(folder):
    slug = folder.name
    audit = read(folder / 'Audit.lean')
    module, = re.findall(r'^import ([\w.]+)$', audit.decode(), re.M)
    lib = module.split('.')[0]
    if lib not in ('Jha', 'Four', 'DK'):
        raise ValueError(module)
    base = {'Jha': ROOT, 'Four': FINITE, 'DK': ROOT / 'dousse-kim'}[lib]
    data = {name: read(folder / name)
            for name in ('proof.tex', 'proof.pdf', 'verification.txt')}
    names = re.findall(r'^#check (\S+)$', audit.decode(), re.M)
    log = data['verification.txt'].decode()
    passed = re.findall(r'^PASS: (\S+) and its dependencies replayed', log, re.M)
    if not names or sorted(names) != sorted(passed) or 'error:' in log:
        raise ValueError(f'Check the replay log for {slug}')
    data['check.sh'] = read(HERE / ('check-c.sh' if lib == 'DK' else 'check-ab.sh'))
    data['lean/Audit.lean'] = audit
    for filename in ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json', 'Replay.lean'):
        data['lean/' + filename] = read(base / 'lean' / filename)

    def include(mod):
        name = 'lean/' + mod.replace('.', '/') + '.lean'
        if name in data:
            return
        data[name] = read(base / name)
        for dep in re.findall(r'^import ([\w.]+)$', data[name].decode(), re.M):
            if dep.startswith(lib + '.'):
                include(dep)

    include(module)
    if module != lib:
        data['lean/' + lib + '.lean'] = f'import {module}\n'.encode()
    for name in SUPPLEMENTS.get(slug, ()):
        data[name] = read(base / name)
    guide = read(folder / 'README.md').decode()
    heading = next(s for s in guide.splitlines() if s.startswith('# '))
    overview = guide.split('## Result\n', 1)[1].split('## Sources\n', 1)[0]
    overview = overview.replace('](../../', '](https://github.com/nogongpal-pixel/Mathematical-Research/blob/main/')
    if slug == 'jha-weight-three':
        overview = overview.replace(
            '](https://github.com/nogongpal-pixel/Mathematical-Research/blob/main/finite-congruences/check/singer_jha.py)',
            '](check/singer_jha.py)')
    data['README.md'] = (heading + '\n\n' + overview + '''## Files

[Reading edition](proof.pdf) · [LaTeX](proof.tex) · [Lean targets](lean/Audit.lean) · [Replay record](verification.txt)

The local Lean imports are included. Install Git, elan and Bash. The first
run downloads the pinned toolchain and Mathlib. From the extracted folder run

~~~sh
sha256sum -c SHA256SUMS.txt
(cd lean && lake exe cache get)
bash check.sh
~~~

The checker reports the types and hypotheses, then replays the selected
declarations and their dependencies from an empty Lean kernel.
The scope is stated above and at the end of the PDF. To typeset the text
use pdfLaTeX three times on proof.tex. See the online guide for references
and supplementary checks.

The author requested the research. OpenAI Codex produced the arguments,
manuscript, code and checks. No independent peer review is claimed.

''' + 'https://github.com/nogongpal-pixel/Mathematical-Research/tree/main/problems/'
            + slug + '\n').encode()
    data['SHA256SUMS.txt'] = hashes(data)
    return data


def prime_power_contents(folder):
    project = folder / 'lean'
    data = {name: read(folder / name) for name in
            ('proof.tex', 'proof.pdf', 'verification.txt', 'proof-notes.md')}
    for name in ('Audit.lean', 'Replay.lean', 'check.sh', 'lakefile.toml',
                 'lake-manifest.json', 'lean-toolchain', 'modules.txt', 'targets.txt',
                 'LICENSE-PaperLib.txt', 'NOTICE.md'):
        data['lean/' + name] = read(project / name)

    modules = data['lean/modules.txt'].decode().splitlines()
    module_name = r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*'
    if (not modules or len(modules) != len(set(modules))
            or any(not re.fullmatch(module_name, name) for name in modules)):
        raise ValueError('Invalid prime-power module list')
    for module in modules:
        name = 'lean/' + module.replace('.', '/') + '.lean'
        data[name] = read(folder / name)
    for name, source in data.items():
        if name.endswith('.lean'):
            for dep in re.findall(r'^import ([\w.]+)$', source.decode(), re.M):
                path = 'lean/' + dep.replace('.', '/') + '.lean'
                if (folder / path).is_file() and path not in data:
                    raise ValueError(f'{name} imports missing archive member {path}')

    targets = data['lean/targets.txt'].decode().splitlines()
    audit = data['lean/Audit.lean'].decode()
    log = data['verification.txt'].decode()
    passed = re.findall(r'^PASS: (\S+) and its dependencies replayed at trust level zero\.$', log, re.M)
    if (not targets or len(targets) != len(set(targets))
            or len(passed) != sum(line.startswith('PASS:') for line in log.splitlines())
            or re.findall(r'^#check (\S+)$', audit, re.M) != targets
            or re.findall(r'^#print axioms (\S+)$', audit, re.M) != targets
            or passed != targets or 'error:' in log):
        raise ValueError('Check the prime-power audit, selected targets and kernel replay record')

    data['check.sh'] = b"""#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 0 ]]; then echo 'In the extracted package, run bash check.sh.' >&2; exit 2; fi
exec bash "$(dirname "$0")/lean/check.sh"
"""
    check = FINITE / 'check/towers.py'
    if check.is_file():
        data['check/towers.py'] = read(check)
    data['README.md'] = b"""# Jha section 10 (4), prime powers

Read the [paper](proof.pdf) and [proof notes](proof-notes.md). The
[Lean audit](lean/Audit.lean) lists the selected statements. The
[verification record](verification.txt) gives their types and kernel replay results.

Jha's [Theorems 4.1, 6.2 and 6.1](https://doi.org/10.5281/zenodo.24769400)
give the prime cases for VII, VIII and IX. The paper compares VII with
[Theorem B](https://doi.org/10.5281/zenodo.24817103) and derives the extra
Bernoulli digit for all three series at prime powers.

## Reproduce the kernel check

Install Git, elan and Bash. In the extracted directory, run

```sh
sha256sum -c SHA256SUMS.txt
(cd lean && lake exe cache get)
bash check.sh
```

The project pins Lean and Mathlib. Its checker builds the local modules, prints
the selected statements and axioms, and replays their dependencies from an
empty Lean kernel. The first run needs internet access for the pinned dependencies.

The archive includes the [LaTeX source](proof.tex), [Lean module list](lean/modules.txt),
[selected targets](lean/targets.txt), and [source acknowledgments](lean/NOTICE.md).
"""
    if 'check/towers.py' in data:
        data['README.md'] += b'\nRun `python3 check/towers.py` with SymPy installed for independent finite examples.\n'
    data['SHA256SUMS.txt'] = hashes(data)
    return data


def dk72_contents(folder):
    # This manuscript ships both a standalone Lean project and a full archive.
    project = folder / 'Lean'
    modules = read(project / 'modules.txt').decode().splitlines()
    sources = [name + '.lean' for name in modules]
    sources += ['Audit.lean', 'Replay.lean', 'README.md', 'check.sh', 'verify.sh',
                'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'modules.txt',
                'targets.txt', 'logs/build.txt', 'logs/replay.txt', 'logs/types.txt']
    lean = {name: read(project / name) for name in sources}
    targets = lean['targets.txt'].decode().splitlines()
    audit = re.findall(r'^#check (\S+)$', lean['Audit.lean'].decode(), re.M)
    passed = re.findall(r'^PASS: (\S+) and its dependencies replayed at trust level zero\.$',
                        lean['logs/replay.txt'].decode(), re.M)
    if not targets or targets != audit or targets != passed:
        raise ValueError('Check the Dousse–Kim 7.2 audit and replay log')
    lean['SHA256SUMS'] = hashes(lean)
    if read(project / 'SHA256SUMS') != lean['SHA256SUMS']:
        raise ValueError('Check the Dousse–Kim 7.2 Lean manifest')
    data = {'Lean/' + name: body for name, body in lean.items()}
    for name in ('README.md', 'README-ko.md', 'Widths.md', 'paper/DK72.pdf', 'paper/DK72.tex',
                 'paper/DK72-ko.pdf', 'paper/DK72-ko.tex', 'checks/CROSSCHECK.md',
                 'checks/box_check.txt', 'checks/dk_small.py', 'checks/dk_tail.py',
                 'checks/independent_box.cpp', 'checks/independent_tail.py',
                 'checks/small.txt', 'checks/tail.txt', 'checks/tail_check.txt'):
        data[name] = read(folder / name)
    data['SHA256SUMS'] = hashes(data)
    if read(folder / 'SHA256SUMS') != data['SHA256SUMS']:
        raise ValueError('Check the Dousse–Kim 7.2 full manifest')
    return lean, data


def hook_contents(folder):
    """Keep the joint manuscript, sources and two replay logs together."""
    names = ['README.md', 'paper/main.tex', 'paper/HookBias.pdf',
             'audit/generating.txt', 'audit/generating_check.py',
             'audit/recurrence.txt', 'audit/recurrence_check.py',
             'audit/report.md', 'audit/review-ko.md', 'audit/search.tsv']
    lean_names = ['README.md', 'check.sh', 'lean-toolchain', 'lakefile.toml',
                  'lake-manifest.json', 'replay.txt', 'replay-repeat.txt',
                  'Audit.lean', 'Replay.lean']
    script = read(folder / 'lean/check.sh').decode()
    modules, = re.findall(r'^for m in ([A-Za-z0-9_ ]+); do$', script, re.M)
    lean_names.extend(f'{mod}.lean' for mod in modules.split())
    lean = {name: read(folder / 'lean' / name) for name in lean_names}
    targets = re.findall(r'^#print axioms (Hook\.\w+)$', lean['Audit.lean'].decode(), re.M)
    for run in ('replay.txt', 'replay-repeat.txt'):
        log = lean[run].decode()
        passed = re.findall(r'^PASS: (Hook\.\w+) and its dependencies replayed at trust level zero\.$',
                            log, re.M)
        printed = re.findall(r"^'(Hook\.\w+)' depends on axioms: \[([^\]]*)\]$", log, re.M)
        if (len(set(targets)) != 8 or passed != targets or 'error:' in log
                or [name for name, _ in printed] != targets
                or 'Transitive closure: 17371 declarations' not in log
                or any(set(a.split(', ')) != {'propext', 'Classical.choice', 'Quot.sound'}
                       for _, a in printed)):
            raise ValueError(f'Check the hook-bias targets and {run}')
    data = {name: read(folder / name) for name in names}
    data.update({f'lean/{key}': value for key, value in lean.items()})
    data['SHA256SUMS'] = hashes(data)
    if read(folder / 'SHA256SUMS') != data['SHA256SUMS']:
        raise ValueError('Check the hook-bias manifest')
    return lean, data


def ladder_contents(folder, check):
    # Import only the modules named by the library root, never the Lake cache.
    files = ['README.md', 'ARXIV.md', 'check.sh', 'ladder.pdf', 'ladder.tex',
             'checks/check_algebra.py', 'checks/check_bds.py',
             'checks/check_supports.py', 'checks/moments.py', 'checks/requirements.txt',
             'lean/LadderBox.lean', 'lean/README.md', 'lean/lake-manifest.json',
             'lean/lakefile.toml', 'lean/lean-toolchain', 'lean/Replay.lean',
             'lean/Statements.lean', 'lean/replay.txt', 'lean/statements.txt']
    data = {name: read(folder / name) for name in files}
    build_archive(folder / 'ladder-arxiv.zip', {'ladder.tex': data['ladder.tex']}, check)
    data['ladder-arxiv.zip'] = read(folder / 'ladder-arxiv.zip')

    imports = re.findall(r'^import (LadderBox\.\w+)$', data['lean/LadderBox.lean'].decode(), re.M)
    modules = ['LadderBox', *imports]
    log = data['lean/replay.txt'].decode()
    rows = re.findall(r'^(LadderBox(?:\.\w+)?)  (\d+) declarations$', log, re.M)
    total = sum(int(count) for _, count in rows)
    summary = f'Kernel replay passed for {total} declarations in {len(rows)} modules.'
    if (not imports or len(set(modules)) != len(modules)
            or sorted(modules) != sorted(mod for mod, _ in rows)
            or not log.rstrip().endswith(summary) or 'error:' in log):
        raise ValueError('Check the ladder-box imports and replay counts')
    for mod in imports:
        name = 'lean/' + mod.replace('.', '/') + '.lean'
        data[name] = read(folder / name)

    targets = ['Ordered.four_coefficients', 'Ordered.equation_one',
               'Ordered.appendix_A3_A6', 'BesselFormal.all_loops']
    audit = data['lean/Statements.lean'].decode()
    types = data['lean/statements.txt'].decode()
    printed = re.findall(r"^'LadderBox\.([\w.]+)' depends on axioms: \[([^\]]*)\]$", types, re.M)
    axioms = re.findall(r'^Axioms used: #\[([^\]]*)\]$', log, re.M)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    if (re.findall(r'^#check (\S+)$', audit, re.M) != targets
            or re.findall(r'^#print axioms (\S+)$', audit, re.M) != targets
            or re.findall(r'^LadderBox\.([\w.]+) ', types, re.M) != targets
            or [name for name, _ in printed] != targets or 'error:' in types
            or len(axioms) != 1 or set(axioms[0].split(', ')) != allowed
            or any(set(names.split(', ')) != allowed for _, names in printed)):
        raise ValueError('Check the ladder-box statements and axioms')
    data['SHA256SUMS.txt'] = hashes(data)
    return data


def a3_contents(folder, check):
    """Check the A3 project, its recorded replay and both smaller archives."""
    files = ['README.md', 'README.ko.md', 'PROBLEM.md', 'check.sh', 'a3.pdf',
             'a3.tex', 'checks/README.md',
             'checks/check_symbols.py', 'checks/results.txt', 'checks/results7.txt',
             'lean/A3.lean', 'lean/README.md', 'lean/Statements.lean', 'lean/Replay.lean',
             'lean/lakefile.toml', 'lean/lake-manifest.json', 'lean/lean-toolchain',
             'lean/verify.sh', 'lean/verify.txt', 'lean/statements.txt', 'lean/replay.txt']
    data = {name: read(folder / name) for name in files}
    # Follow the local imports rather than copying generated Lean artifacts.
    pending, modules = ['A3'], set()
    while pending:
        mod = pending.pop()
        if mod in modules:
            continue
        modules.add(mod)
        name = 'lean/' + mod.replace('.', '/') + '.lean'
        data[name] = read(folder / name)
        pending.extend(re.findall(r'^import (A3(?:\.\w+)+)$', data[name].decode(), re.M))

    log = data['lean/replay.txt'].decode()
    rows = re.findall(r'^(A3(?:\.\w+)*)  (\d+) declarations$', log, re.M)
    total = sum(int(count) for _, count in rows)
    summary = f'Kernel replay passed for {total} declarations in {len(rows)} modules.'
    if (sorted(modules) != sorted(name for name, _ in rows)
            or not log.rstrip().endswith(summary)
            or not data['lean/verify.txt'].endswith(data['lean/statements.txt'] + data['lean/replay.txt'])
            or 'Axioms used: #[propext, Classical.choice, Quot.sound]' not in log
            or not all(f'Verified A3.{name}\n' in log for name in
                       ('conjecture', 'generating_function', 'Alphabet.rationalDlog_linearIndependent'))):
        raise ValueError('Check the A3 module list, verification logs and replay counts')

    build_archive(folder / 'a3-arxiv.zip', {'a3.tex': data['a3.tex']}, check)
    data['a3-arxiv.zip'] = read(folder / 'a3-arxiv.zip')
    lean = {f'{folder.name}/{name}': body for name, body in data.items()
            if name.startswith('lean/') or name in ('PROBLEM.md', 'a3.pdf', 'a3.tex')}
    build_archive(folder / 'a3-lean.zip', lean, check)
    data['a3-lean.zip'] = read(folder / 'a3-lean.zip')
    data['SHA256SUMS.txt'] = hashes(data)
    return data


def mst87_contents(folder, check):
    """Keep the original Lean archive byte-for-byte and build the paper package."""
    files = ['README.ko.md', 'verification.txt', 'theorem-only.txt', 'build.txt',
             'kernel-raw.txt', 'lean-sha256.txt']
    data = {name: read(folder / name) for name in files}
    project = {}
    for line in data['lean-sha256.txt'].decode().splitlines():
        digest, name = line.split('  ', 1)
        if not name.startswith('lean/') or '..' in Path(name).parts or name in project:
            raise ValueError(f'Unexpected MST 8.7 source path {name}')
        project[name] = read(folder / name)
        if hashlib.sha256(project[name]).hexdigest() != digest:
            raise ValueError(f'Changed MST 8.7 source {name}')
    if hashes(project) != data['lean-sha256.txt']:
        raise ValueError('Check the Lean source manifest')
    data.update(project)
    for name in ('gaps.md', 'reduction.md', 'seven.md', 'sevencheck.py', 'process.py', 'p2.py'):
        data['notes/' + name] = read(folder / 'notes' / name)
    targets = data['lean/targets.txt'].decode().splitlines()
    audit = data['lean/Audit.lean'].decode()
    raw = data['kernel-raw.txt'].decode()
    if (len(set(targets)) != 57 or len(targets) != 57
            or re.findall(r'^#check (\S+)$', audit, re.M) != targets
            or re.findall(r'^#print axioms (\S+)$', audit, re.M) != targets
            or re.findall(r'^PASS: (\S+) and its dependencies replayed at trust level zero\.$',
                          raw, re.M) != targets
            or not data['verification.txt'].endswith(data['kernel-raw.txt'])
            or 'MST87.conjecture_8_7_dvd' not in targets):
        raise ValueError('Check MST 8.7 targets and replay logs')
    lean = folder / 'MST87-Conjecture-8.7-Lean.zip'
    # The original replay snapshot has an earlier Korean README. Preserve it
    # exactly, and check every source and record against the working tree.
    digest = '3eb65562f95f79cd6d3093a47f1b880e2b24b68a074205feb70b58b02a1cd96a'
    if hashlib.sha256(read(lean)).hexdigest() != digest:
        raise ValueError('The original MST 8.7 replay archive has changed')
    with ZipFile(lean) as z:
        snapshot = {**data, 'README.ko.md': z.read('README.ko.md')}
    build_archive(lean, snapshot, True)
    for name in ('proof.pdf', 'proof.tex', 'README.md', 'computation.txt', 'check/parameters.py',
                 'check/minimal.py', 'check/verify.cpp', 'check/verify.py', 'check/run.sh',
                 'check/requirements.txt'):
        data[name] = read(folder / name)
    build_archive(folder / 'mst87-arxiv.zip', {'proof.tex': data['proof.tex']}, check)
    guide = data['README.md'].decode()
    repo = 'https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/'
    for name in (folder.name + '.zip', 'mst87-arxiv.zip', lean.name):
        guide = guide.replace('](' + name + ')', '](' + repo + folder.name + '/' + name + ')')
    data['README.md'] = guide.encode()
    data['check.sh'] = b'#!/usr/bin/env bash\nset -euo pipefail\nexec bash "$(dirname "$0")/lean/check.sh" "$@"\n'
    data['SHA256SUMS.txt'] = hashes(data)
    return data


def growth_contents(folder):
    """Verify the separate source bundles and collect the complete growth archive."""
    files = ('README.md', 'README.ko.md', 'main.tex', 'proof.pdf', 'Sources.md',
             'count_check.py', 'check_examples.py', 'counts.csv', 'replay.txt', 'lean/check.sh')
    data = {name: read(folder / name) for name in files}
    lean = folder / 'lean'
    names = ['check.py', 'lean-toolchain', 'targets.txt', 'verification.txt',
             'SHA256SUMS', 'README.ko.md', 'Proof.ko.md', 'Obligations.ko.md', 'Bridge.ko.md']
    names.extend(p.name for p in lean.glob('*.lean'))
    proof = {name: read(lean / name) for name in names}
    manifest = proof['SHA256SUMS'].splitlines()
    if sorted(manifest) != sorted(hashes({k: v for k, v in proof.items()
                                           if k != 'SHA256SUMS'}).splitlines()):
        raise ValueError('The queens growth sources differ from the verified manifest')
    # Both original archives are inputs, including their original timestamps.
    build_archive(folder / 'QueensFormal-v3.zip',
                  {'QueensFormal/' + name: body for name, body in proof.items()}, True)
    build_archive(folder / 'Hexagon-source.zip', {'main.tex': data['main.tex']}, True)
    data.update({'lean/' + name: body for name, body in proof.items()})
    base = 'https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-growth/'
    for filename in ('README.md', 'README.ko.md'):
        guide = data[filename].decode()
        for bundle in ('QueensFormal-v3.zip', 'Hexagon-source.zip', 'n-queens-growth.zip'):
            guide = guide.replace('](' + bundle + ')', '](' + base + bundle + ')')
        data[filename] = guide.encode()
    data['SHA256SUMS.txt'] = hashes(data)
    return data


def standalone_contents(folder, module, archive, extras=()):
    """Collect a standalone manuscript, its local Lean imports and the replay record."""
    files = ('README.md', 'proof.tex', 'proof.pdf', 'verification.txt',
             'lean/Audit.lean', 'lean/Replay.lean', 'lean/check.sh', f'lean/{module}.lean',
             'lean/lakefile.toml', 'lean/lake-manifest.json', 'lean/lean-toolchain',
             'lean/targets.txt', *extras)
    data = {name: read(folder / name) for name in files}
    # ACKO reuses the finite-product helpers from KS. Never include the Lake cache.
    for lib in sorted({module, 'KS'}):
        for path in sorted((folder / 'lean' / lib).glob('*.lean')):
            data[path.relative_to(folder).as_posix()] = read(path)
    for name, body in data.items():
        if name.endswith('.lean'):
            for dep in re.findall(r'^import ((?:KS|ACKO)(?:\.\w+)*)$', body.decode(), re.M):
                path = 'lean/' + dep.replace('.', '/') + '.lean'
                if path not in data:
                    raise ValueError(f'{name} imports missing archive member {path}')

    targets = data['lean/targets.txt'].decode().splitlines()
    audit = data['lean/Audit.lean'].decode()
    log = data['verification.txt'].decode()
    passed = re.findall(r'^PASS: (\S+) and its dependencies replayed at trust level zero\.$', log, re.M)
    if (not targets or len(targets) != len(set(targets))
            or re.findall(r'^#check (\S+)$', audit, re.M) != targets
            or re.findall(r'^#print axioms (\S+)$', audit, re.M) != targets
            or passed != targets or len(passed) != len(re.findall(r'^PASS:', log, re.M))
            or sorted(re.findall(r'^Axiom: (\S+)$', log, re.M)) !=
            ['Classical.choice', 'Quot.sound', 'propext']
            or 'error:' in log or 'sorryAx' in log):
        raise ValueError(f'Check the {module} statements, targets and kernel record')
    if module == 'ACKO' and not {'ACKO.acko_4_5', 'ACKO.strict_iff', 'ACKO.equality_iff',
                                 'ACKO.positive_expansion'} <= set(targets):
        raise ValueError('Incomplete ACKO audit')

    repo = 'https://github.com/nogongpal-pixel/Mathematical-Research/'
    for name in ('README.md', 'README.ko.md'):
        if name not in data:
            continue
        guide = data[name].decode().replace('](../../', '](' + repo + 'blob/main/')
        for filename in (archive, folder.name + '.zip'):
            guide = guide.replace('](' + filename + ')',
                                  '](' + repo + 'raw/main/problems/' + folder.name + '/' + filename + ')')
        data[name] = guide.encode()
    if module == 'KS':
        data['check.sh'] = b"""#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/lean/check.sh" "$@"
"""
    data['SHA256SUMS.txt'] = hashes(data)
    return data


def lang_contents(folder, check):
    """Package the research bundle and the bilingual edition from the same sources."""
    files = (
        'lang-vi.tex', 'lang-vi.pdf',
        'checks/fredholm.py', 'checks/pressure.py', 'checks/rapidity.py',
        'checks/results.txt', 'checks/verify_lang.py',
        'lean/Lang12.lean', 'lean/Lang12/Value.lean', 'lean/Lang12/Slope.lean',
        'lean/README.md', 'lean/Replay.lean', 'lean/Statements.lean',
        'lean/lake-manifest.json', 'lean/lakefile.toml', 'lean/lean-toolchain',
        'lean/replay.txt', 'lean/verify.sh', 'lean/verify.txt',
    )
    data = {name: read(folder / name) for name in files}
    log = data['lean/replay.txt'].decode()
    targets = re.findall(r'^#check (Lang12\.\w+)$', data['lean/Statements.lean'].decode(), re.M)
    if (len(targets) != 12 or set(targets) != set(re.findall(r'^Verified (\S+)$', log, re.M))
            or not {'Lang12.value_checked', 'Lang12.slope_checked', 'Lang12.not_alternating'} <= set(targets)
            or not log.rstrip().endswith('Kernel replay passed for 51 declarations in 3 modules.')
            or not data['lean/verify.txt'].endswith(data['lean/replay.txt'])):
        raise ValueError('Check the Lang rational certificate and replay log')
    build_archive(folder / 'lang-vi-arxiv.zip', {'lang-vi.tex': data['lang-vi.tex']}, check)
    data['lang-vi-arxiv.zip'] = read(folder / 'lang-vi-arxiv.zip')
    original = read(folder / 'README.ko.md')
    bundle_guide = original.replace(b'(lang-vi-bundle.zip)', (
        b'(https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/'
        b'problems/lang-conjecture-vi/lang-vi-bundle.zip)'))
    build_archive(folder / 'lang-vi-bundle.zip', {**data, 'README.md': bundle_guide}, check)
    data['README.md'] = read(folder / 'README.md')
    data['README.ko.md'] = original.replace(b'(lang-vi-bundle.zip)', (
        b'(https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/'
        b'problems/lang-conjecture-vi/lang-conjecture-vi.zip)'))
    data['check.sh'] = read(folder / 'check.sh')
    data['SHA256SUMS.txt'] = hashes(data)
    return data


def build_archive(archive, data, check):
    if not check:
        with ZipFile(archive, 'w') as z:
            for name, body in sorted(data.items()):
                entry = ZipInfo(name, (2026, 12, 20, 0, 0, 0))
                entry.create_system = 3
                entry.external_attr = (0o100755 if name.endswith('.sh') else 0o100644) << 16
                z.writestr(entry, body, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(archive) as z:
        if (sorted(z.namelist()) != sorted(data) or z.testzip() is not None
                or any(z.read(name) != body for name, body in data.items())):
            raise ValueError(f'Archive differs from current sources: {archive.name}')
    print(f'{archive.name}  {len(data)} entries verified')


def build(folder, check):
    if folder.name == 'dousse-kim-7-2':
        lean, data = dk72_contents(folder)
        build_archive(folder / 'DK72-Lean.zip', lean, check)
    elif folder.name == 'hook-bias':
        lean, data = hook_contents(folder)
        build_archive(folder / 'hook-bias-lean.zip', lean, check)
        build_archive(folder / 'hook-bias-arxiv.zip', {'main.tex': data['paper/main.tex']}, check)
    elif folder.name == 'maity-saikia-talukdar-8-7':
        data = mst87_contents(folder, check)
    elif folder.name == 'n-queens-growth':
        data = growth_contents(folder)
    elif folder.name == 'n-queens-universal':
        extras = ('README.ko.md', 'boards.html', 'example-68.json', 'lean/construct.py',
                  'lean/generate.py', 'lean/seeds.json', 'lean/QueensInsertion.lean',
                  'lean/Conditions.lean', 'lean/Construction.lean', 'lean/Tail.lean',
                  'lean/Range.lean', 'lean/Seeds.lean', 'lean/Matching.lean', 'lean/Bridge.lean')
        data = standalone_contents(folder, 'Universal', 'queens-universal-source.zip', extras)
        build_archive(folder / 'queens-universal-source.zip', {'proof.tex': data['proof.tex']}, check)
    elif folder.name == 'n-queens-insertion':
        data = standalone_contents(folder, 'QueensInsertion', 'queens-source.zip', ('README.ko.md',))
        build_archive(folder / 'queens-source.zip', {'proof.tex': data['proof.tex']}, check)
    elif folder.name == 'acko-4-5':
        data = standalone_contents(folder, 'ACKO', 'acko-arxiv.zip',
                                   ('README.ko.md', 'check_strings.py', 'strings.txt'))
        build_archive(folder / 'acko-arxiv.zip', {'proof.tex': data['proof.tex']}, check)
    elif folder.name == 'kalita-saikia-6-1':
        data = standalone_contents(folder, 'KS', 'kalita-saikia-arxiv.zip')
        build_archive(folder / 'kalita-saikia-arxiv.zip', {'proof.tex': data['proof.tex']}, check)
    elif folder.name == 'lang-conjecture-vi':
        data = lang_contents(folder, check)
    elif folder.name == 'a3-symbols':
        data = a3_contents(folder, check)
    elif folder.name == 'ladder-box':
        data = ladder_contents(folder, check)
    elif folder.name == 'jha-prime-powers':
        data = prime_power_contents(folder)
    else:
        data = contents(folder)
    build_archive(folder / (folder.name + '.zip'), data, check)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Compare without writing')
    parser.add_argument('problems', nargs='*')
    args = parser.parse_args()
    slugs = sorted({p.parent.name for p in HERE.glob('*/Audit.lean')} |
                   {'dousse-kim-7-2', 'jha-prime-powers', 'ladder-box', 'hook-bias', 'a3-symbols',
                    'lang-conjecture-vi', 'kalita-saikia-6-1',
                    'maity-saikia-talukdar-8-7', 'acko-4-5', 'n-queens-insertion', 'n-queens-universal',
                    'n-queens-growth'})
    for slug in args.problems or slugs:
        if slug not in slugs:
            parser.error(f'Unknown problem {slug}')
        build(HERE / slug, args.check)
