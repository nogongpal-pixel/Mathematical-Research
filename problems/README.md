# Proofs by problem

[Problem index](../README.md) · [한국어 목차](../README.ko.md) · [Full manuscripts](../downloads/README.md) · [Prior work](../PRIOR-WORK.md#english)

Each folder contains a PDF, LaTeX source, a statement audit, recorded Lean output and a ZIP with the Lean sources needed to run that audit. The two hook inequalities share one paper and one checker. The entries for manuscripts C–E and G–K each contain a complete paper. Other editions retain the numbering in their parent manuscripts. Sections or theorem numbers may skip ahead.

| Problem | Main statement or limitation | Selected statements |
| --- | --- | ---: |
| [Andrews–Chan–Kim–Osburn (4.5)](acko-4-5/) | For each $k\ge1$, the two series have equal coefficients below $2k-1$ and $A_k(n)>B_k(n)$ from degree $2k-1$ onward | [12](acko-4-5/lean/Audit.lean) |
| [Maity–Saikia–Talukdar 8.7](maity-saikia-talukdar-8-7/) | All three congruences modulo 512, from the cardinality of the original set | [57](maity-saikia-talukdar-8-7/lean/Audit.lean) |
| [Kalita–Saikia 6.1](kalita-saikia-6-1/) | Both parts and the stronger congruences, starting from the generating product | [17](kalita-saikia-6-1/lean/Audit.lean) |
| [Lang Conjecture VI](lang-conjecture-vi/) | Two negative coefficients at $n=12$. Lean verifies the finite rational calculation. | [12](lang-conjecture-vi/lean/Statements.lean) |
| [He–Li–Yang A₃ symbols](a3-symbols/) | Dimension in every positive weight under the physical first-entry condition | [15](a3-symbols/lean/Statements.lean) |
| [Rogers–Ramanujan and little Göllnitz hooks](hook-bias/) | Both eventual inequalities for $t\ge 3$ use the respective one-hook limit | [8](hook-bias/lean/Audit.lean) |
| [Feynman ladder box](ladder-box/) | Four coefficients from the positive Schwinger definition and the formal generating function | [4](ladder-box/lean/Statements.lean) |
| [Dousse–Kim 7.2](dousse-kim-7-2/) | Weak unimodality for all nonnegative dimensions at $t=1$ | [16](dousse-kim-7-2/Lean/Audit.lean) |
| [Dousse–Kim 4.4](dousse-kim-4-4/) | All coefficients, for every positive integer $n$ | [1](dousse-kim-4-4/Audit.lean) |
| [Jha 9.5](jha-9-5/) | Divisibility of the rational sum after cancellation | [1](jha-9-5/Audit.lean) |
| [Jha (9)](jha-equation-9/) | Convergence and value via the Wilf–Zeilberger proof | [1](jha-equation-9/Audit.lean) |
| [Weight three](jha-weight-three/) | Residue 1 in both depth-one sums. Includes the regular formula at 7, the [Singer–Zhao comparison](../finite-congruences/lean/Four/SZMain.lean) and a [finite-field witness](../finite-congruences/lean/Four/SZField.lean). | [8](jha-weight-three/Audit.lean) |
| [Weight four](jha-weight-four/) | Three identities and the projected ranks for every prime $p>5$ | [14](jha-weight-four/Audit.lean) |
| [Prime powers](jha-prime-powers/) | Three rational congruences for every prime $p>5$ and exponent $r\ge1$ | [6](jha-prime-powers/lean/Audit.lean) |
| [Ni 3.1](ni-3-1/) | Both odd residue classes | [6](ni-3-1/Audit.lean) |
| [Guo–Schlosser 3](guo-schlosser-3/) | Reduced-numerator counterexamples for both truncations | [3](guo-schlosser-3/Audit.lean) |
| [Guo–Schlosser fourth power](guo-schlosser-fourth-power/) | Both truncations modulo $\Phi_n(q)^4$, the two signed cases and the prime specialization | [4](guo-schlosser-fourth-power/Audit.lean) |

The [combined replay guide](../verification/) includes a source manifest and additional checks of the dependencies of Lang, A₃ and the ladder box in an empty kernel.

## Research notes on symmetric queens

[Central insertion](n-queens-insertion/) · [PDF](n-queens-insertion/proof.pdf) · [Lean](n-queens-insertion/lean/QueensInsertion.lean) · [Replay](n-queens-insertion/verification.txt) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-insertion/n-queens-insertion.zip)

This standalone project uses Lean 4.19.0 with no Mathlib dependency. Run `bash problems/check.sh n-queens-insertion` from the repository root or `bash lean/check.sh` inside the extracted ZIP. The replay covers all 17 theorems, including the necessary and sufficient condition for insertion and the counterexample.

[Existence by central insertion](n-queens-universal/) · [PDF](n-queens-universal/proof.pdf) · [Lean](n-queens-universal/lean/Universal.lean) · [Replay](n-queens-universal/verification.txt) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-universal/n-queens-universal.zip)

This follow-up checks the construction and Ahrens’s existence statement in Hexagon Problem 18(1). Run `bash problems/check.sh n-queens-universal` from the repository root or `bash lean/check.sh` in the extracted ZIP. It uses Lean 4.19.0, Bash 4+, awk, diffutils and Python 3.10+. The kernel replays nine targets and their dependencies.

[Growth of the two counts](n-queens-growth/) · [PDF](n-queens-growth/proof.pdf) · [Lean](n-queens-growth/lean/Main.lean) · [Replay](n-queens-growth/lean/verification.txt) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-growth/n-queens-growth.zip)

For Hexagon Problem 18(2), run `bash problems/check.sh n-queens-growth` at the repository root or `bash lean/check.sh` in the complete ZIP. This checks the numerical examples and replays 1,011 targets with Lean 4.19.0, Python 3.10+ and Bash. The grid limit is unconditional. The separate comparison to ordinary queens assumes their root law.

## Research note on the quartic K3 SYZ base

[Edge midpoint error](k3-midpoint/) · [English paper](k3-midpoint/K3-midpoint-v3-en.pdf) · [Korean report](k3-midpoint/K3-midpoint-v3.pdf) · [Lean](k3-midpoint/K3Lean/K3/Extension.lean) · [Replay](k3-midpoint/K3Lean/audit/status.txt) · [Bilingual sources](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3-bilingual-source.zip) · [Full ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3.zip)

The three-point limit is unconditional. The [single-point result](k3-midpoint/K3Lean/audit/conclusions.log) still requires estimates. This project uses Lean 4.35.0 and its own [verification scripts](k3-midpoint/#downloads-and-verification). Run `bash K3Lean/verify.sh --replay` in the extracted full ZIP or `bash problems/k3-midpoint/K3Lean/verify.sh` from a clone.

## Mirror symmetry

[Six drafts and Lean sources](mirror-periods/) · [한국어 안내](mirror-periods/README.ko.md) · [Zero-mutable triangles](mirror-periods/paper/triangles.pdf) · [Verification](mirror-periods/lean/audit/status.txt)

## Recheck a single ZIP

Install Git, [elan](https://github.com/leanprover/elan) and Bash. Download one ZIP from the [index](../README.md) and extract it into a new folder. For **Dousse–Kim 7.2** use the following commands in the extracted folder on Linux. For the Lean-only ZIP, omit `cd Lean`.

```sh
sha256sum -c SHA256SUMS
cd Lean
lake exe cache get
bash check.sh
```

For **hook bias**, run the following in the extracted full package. The Lean-only ZIP starts in the Lean directory, so skip the first two commands there.

~~~sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake env bash check.sh
~~~

For the Lean-only ZIP of **Maity–Saikia–Talukdar 8.7**, run `sha256sum -c lean-sha256.txt`, then `cd lean`, `lake exe cache get` and `bash check.sh`.

For **Andrews–Chan–Kim–Osburn (4.5)**, run these commands in the extracted folder. The [Python script](acko-4-5/check_strings.py) separately compares the two interpretations of coincident forbidden part sizes at $k=1$, $n=45$. Its [output](acko-4-5/strings.txt) is included in the ZIP.

~~~sh
sha256sum -c SHA256SUMS.txt
(cd lean && lake exe cache get)
bash lean/check.sh
python3 -B check_strings.py
~~~

For the other problem ZIPs, run

```sh
sha256sum -c SHA256SUMS.txt
(cd lean && lake exe cache get)
bash check.sh
```

For manuscripts A–K, Lean and Mathlib are pinned to version 4.24.0. The first run needs network access to install the toolchain and Mathlib. The independent packages contain the local imports of the selected module, including shared definitions. For weight four, the package keeps the relative paths between the elimination scripts and Lean.

## Recheck a clone

Use the existing projects from the repository root. Only the project for the selected problem needs its cache. To run a different problem, substitute its folder name in the command.

```sh
# Manuscript A, Jha 9.5 and Equation (9)
(cd lean && lake exe cache get)
bash problems/check.sh jha-9-5

# Manuscript B, Ni, Guo–Schlosser and the two weight problems
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh ni-3-1

# Manuscript B, Jha §10 (4), including the prime-level evaluations
(cd problems/jha-prime-powers/lean && lake exe cache get)
bash problems/check.sh jha-prime-powers

# Manuscript C, Dousse–Kim Conjecture 4.4
(cd dousse-kim/lean && lake exe cache get)
bash problems/check.sh dousse-kim-4-4

# Manuscript D, Dousse–Kim Conjecture 7.2
(cd problems/dousse-kim-7-2/Lean && lake exe cache get)
bash problems/check.sh dousse-kim-7-2

# Manuscript E, Feynman ladder box
(cd problems/ladder-box/lean && lake exe cache get)
bash problems/check.sh ladder-box

# Manuscript F, the two fixed-length hook inequalities
(cd problems/hook-bias/lean && lake exe cache get)
bash problems/check.sh hook-bias

# Manuscript G, integrable A3 symbols
(cd problems/a3-symbols/lean && lake exe cache get)
bash problems/check.sh a3-symbols

# Manuscript H, Lang pressure polynomials
python3 problems/lang-conjecture-vi/checks/verify_lang.py
(cd problems/lang-conjecture-vi/lean && lake exe cache get)
bash problems/check.sh lang-conjecture-vi

# Manuscript I, Kalita–Saikia Conjecture 6.1
(cd problems/kalita-saikia-6-1/lean && lake exe cache get)
bash problems/check.sh kalita-saikia-6-1

# Manuscript J, Maity–Saikia–Talukdar Conjecture 8.7
(cd problems/maity-saikia-talukdar-8-7/lean && lake exe cache get)
bash problems/check.sh maity-saikia-talukdar-8-7

# Manuscript K, Andrews–Chan–Kim–Osburn (4.5)
(cd problems/acko-4-5/lean && lake exe cache get)
bash problems/check.sh acko-4-5
```

[check.sh](check.sh) routes each problem to its checker for [A and B](check-ab.sh), [the full prime-power proof](jha-prime-powers/lean/check.sh), [C](check-c.sh), [D](dousse-kim-7-2/Lean/check.sh), [E](ladder-box/check.sh), [F](hook-bias/lean/check.sh), [G](a3-symbols/check.sh), [H](lang-conjecture-vi/check.sh), [I](kalita-saikia-6-1/lean/check.sh), [J](maity-saikia-talukdar-8-7/lean/check.sh) or [K](acko-4-5/lean/check.sh). The projects recheck proofs at trust level zero, allowing only `propext`, `Classical.choice` and `Quot.sound`. The printed types show which mathematical hypotheses remain.

The individual problem audits for manuscripts A–D select 60 statements, including intermediate lemmas. Manuscript E prints four main statements and [replays all 3,977 project declarations](ladder-box/lean/replay.txt) with Lean and mathlib preloaded. Manuscript F replays eight targets and their dependencies from an empty kernel environment. The comparison theorems assume the two one-hook ratios as described in the [scope note](hook-bias/#proof-and-verification). Manuscript G [replays 730 local declarations](a3-symbols/lean/replay.txt) over the imported dependencies. Its [15 printed statements](a3-symbols/lean/statements.txt) include the all-weight dimension and generating function. Manuscript H [replays 51 local declarations](lang-conjecture-vi/lean/replay.txt) covering the rational recurrence, its first derivative and the two signs. The analytic reduction is given in the [paper](lang-conjecture-vi/lang-vi.pdf). Manuscript I [replays 17 targets and their dependencies](kalita-saikia-6-1/verification.txt) from an empty kernel. The formal proof starts from Kalita and Saikia’s generating function (1.1). The combinatorial derivation of the product is external. Manuscript J [replays 57 targets](maity-saikia-talukdar-8-7/verification.txt) including the identity between the count and the generating function and the three congruences. Manuscript K [replays 12 targets](acko-4-5/verification.txt) including the positive expansion and the exact conditions for equality and strict inequality. These counts include auxiliary results. The dependency sets overlap, so their sizes must not be added together.

The [A](../lean/README.md) and [B](../finite-congruences/lean/README.md) project guides describe the joint audits. The six B problem editions select 41 statements, including the [six prime-power targets](jha-prime-powers/lean/targets.txt).

## Rebuild and verify the files

For manuscript D, follow the [typesetting instructions](dousse-kim-7-2/README.md) for the English proof and Korean guide. For manuscript E, see the [ladder-box build instructions](ladder-box/README.md#reproduce). For manuscript F, use the [hook-bias build instructions](hook-bias/#reproduce). For manuscript G, see the [A₃ instructions](a3-symbols/#reproduce). For manuscript H, run pdfLaTeX twice on [lang-vi.tex](lang-conjecture-vi/lang-vi.tex). For manuscript K, see the [instructions for (4.5)](acko-4-5/). For manuscripts I, J and the other entries, run pdfLaTeX three times on the chosen source file, for example

```sh
cd problems/ni-3-1
export SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode proof.tex || exit 1
done
```

From the repository root, use Python 3.10 or later to compare the archive entries against the current sources and verify the [distribution checksums](SHA256SUMS.txt).

```sh
python3 problems/package.py --check
(cd problems && sha256sum -c SHA256SUMS.txt)
```

To rebuild a single archive, pass its folder name, for example `python3 problems/package.py ni-3-1`. Run `python3 problems/package.py` with no arguments to rebuild all problem archives. Use `--check` for a read-only comparison.

- Compile the PDFs first. If a formal statement or proof has changed, rerun the corresponding audit and save the new kernel record before packaging.
- Dousse–Kim 7.2 checks its [full](dousse-kim-7-2/SHA256SUMS) and [Lean](dousse-kim-7-2/Lean/SHA256SUMS) manifests. The joint hook paper checks its [manifest](hook-bias/SHA256SUMS).
- For E–K the script packages the submission sources as well as the full ZIPs. It rebuilds the A₃ paper-and-Lean ZIP and the Korean Lang bundle from the same files.
- After extracting the weight-three ZIP, run `python3 -B check/singer_jha.py` to verify the integer calculation and `python3 -B check/export_singer.py --check` to compare both generated Lean files with the certificate data.

The packaging commands compare files to recorded Lean output. They do not run the Lean kernel.
