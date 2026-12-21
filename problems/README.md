# Proofs by problem

[Problem index](../README.md) · [한국어 목차](../README.ko.md) · [Full manuscripts](../downloads/README.md)

Each folder contains a PDF, LaTeX source, a statement audit, recorded Lean output and a ZIP with the Lean sources needed to run that audit. Both Dousse–Kim entries contain a complete paper. Other editions retain the numbering in their parent manuscripts. Sections or theorem numbers may skip ahead.

| Problem | Main statement or limitation | Replay targets |
| --- | --- | ---: |
| [Dousse–Kim 7.2](dousse-kim-7-2/) | Weak unimodality for all nonnegative dimensions at $t=1$ | [16](dousse-kim-7-2/Lean/Audit.lean) |
| [Dousse–Kim 4.4](dousse-kim-4-4/) | All coefficients, for every positive integer $n$ | [1](dousse-kim-4-4/Audit.lean) |
| [Jha 9.5](jha-9-5/) | Divisibility of the rational sum after cancellation | [1](jha-9-5/Audit.lean) |
| [Jha (9)](jha-equation-9/) | Convergence and value via the Wilf–Zeilberger proof | [1](jha-equation-9/Audit.lean) |
| [Weight three](jha-weight-three/) | Residue 1 in both depth-one sums | [2](jha-weight-three/Audit.lean) |
| [Weight four](jha-weight-four/) | Assumes the input rows for each certificate | [6](jha-weight-four/Audit.lean) |
| [Prime powers](jha-prime-powers/) | Finite rows and conditional transfer | [7](jha-prime-powers/Audit.lean) |
| [Ni 3.1](ni-3-1/) | Both odd residue classes | [6](ni-3-1/Audit.lean) |
| [Guo–Schlosser 3](guo-schlosser-3/) | Reduced-numerator counterexamples for both truncations | [3](guo-schlosser-3/Audit.lean) |
| [Guo–Schlosser fourth power](guo-schlosser-fourth-power/) | Requires the concrete local model and passage to polynomial divisibility | [10](guo-schlosser-fourth-power/Audit.lean) |

## Recheck a single ZIP

Install Git, [elan](https://github.com/leanprover/elan) and Bash. Download one ZIP from the [index](../README.md) and extract it into a new folder. For **Dousse–Kim 7.2** use the following commands in the extracted folder on Linux. For the Lean-only ZIP, omit `cd Lean`.

```sh
sha256sum -c SHA256SUMS
cd Lean
lake exe cache get
bash check.sh
```

For the other problem ZIPs, run

```sh
sha256sum -c SHA256SUMS.txt
(cd lean && lake exe cache get)
bash check.sh
```

Lean and Mathlib are pinned to version 4.24.0. The first run needs network access to install the toolchain and Mathlib. The independent packages contain the local imports of the selected module, including shared definitions. For weight four, the package keeps the relative paths between the elimination scripts and Lean.

## Recheck a clone

Use the existing projects from the repository root. Only the project for the selected problem needs its cache. To run a different problem, substitute its folder name in the command.

```sh
# Manuscript A, Jha 9.5 and Equation (9)
(cd lean && lake exe cache get)
bash problems/check.sh jha-9-5

# Manuscript B, six finite congruence entries
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh ni-3-1

# Manuscript C, Dousse–Kim Conjecture 4.4
(cd dousse-kim/lean && lake exe cache get)
bash problems/check.sh dousse-kim-4-4

# Manuscript D, Dousse–Kim Conjecture 7.2
(cd problems/dousse-kim-7-2/Lean && lake exe cache get)
bash problems/check.sh dousse-kim-7-2
```

[check.sh](check.sh) routes each problem to its checker for [A and B](check-ab.sh), [C](check-c.sh) or [D](dousse-kim-7-2/Lean/check.sh). All four projects recheck the target proofs and their dependencies in a fresh Lean kernel environment at trust level zero, allowing only `propext`, `Classical.choice` and `Quot.sound`. The printed types show which mathematical hypotheses remain.

The 53 selected statements include intermediate lemmas. They do not count separate research problems. The dependency sets overlap, so their sizes must not be added together.

For the original joint audits, see [A](../lean/README.md) and [B](../finite-congruences/lean/README.md).

## Rebuild and verify the files

For manuscript D, follow the [typesetting instructions](dousse-kim-7-2/README.md) for the English proof and Korean guide. For other entries, run pdfLaTeX three times on the chosen reading edition, for example

```sh
cd problems/ni-3-1
export SOURCE_DATE_EPOCH=1797782400 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode proof.tex || exit 1
done
```

From the repository root, use Python 3.10 or later to compare the archive entries against the current sources and verify the [distribution checksums](SHA256SUMS.txt).

```sh
python3 problems/package.py --check
(cd problems && sha256sum -c SHA256SUMS.txt)
```

To refresh an archive after updating the proof, rerunning the audit and saving its output as `verification.txt`, use `python3 problems/package.py ni-3-1`. For 7.2, the [full manifest](dousse-kim-7-2/SHA256SUMS) and [Lean manifest](dousse-kim-7-2/Lean/SHA256SUMS) must match the sources and the logs in `Lean/logs/` before repacking. The packager checks the list of successful targets against the audit. It uses the existing logs and PDFs. Neither packaging nor a checksum test runs a proof.
