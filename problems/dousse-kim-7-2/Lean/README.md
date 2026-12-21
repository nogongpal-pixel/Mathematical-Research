# Dousse–Kim Conjecture 7.2 in Lean

The development proves weak unimodality for the overpartition Gaussian polynomial at t = 1 for every pair of natural numbers, including zero. See [Dousse and Kim, arXiv:1701.07915v2](https://arxiv.org/pdf/1701.07915v2#page=18), equations (2.2)–(2.3) and Conjecture 7.2.

## Entry points

```lean
theorem DK72.conjecture_7_2 (m n : ℕ) :
    DK72.Unimodal (DK72.F m n)
theorem DK72.conjecture_7_2_polynomial (m n : ℕ) :
    DK72.Unimodal (fun j => (DK72.original m n).coeff j)
```

Both declarations are in Main.lean. Read QProof/CenterBase.lean and Origin.lean for the definitions. The spec is a sequence of natural numbers with a peak p such that a(j) ≤ a(j+1) for j < p and a(j+1) ≤ a(j) for j ≥ p. The sequence is extended by zero beyond the polynomial's degree. The proof includes the exchange of the two sides. It concerns t = 1 and makes no assertion about Conjecture 7.1.

The polynomial uses the standard Gaussian recurrence in QProof/Gauss.lean. The identity rec_fac in QProof/CenterSymm.lean also identifies it with the q-factorial quotient after clearing the denominator. Origin.lean proves its product formula for the overpartition polynomial agrees coefficient by coefficient with the rectangle recurrence.

## Reproduction

Use Git, elan and a Bash shell. Start in this directory. The toolchain is Lean 4.24.0 and the project pins Mathlib v4.24.0 at f897ebcf72cd16f89ab4577d0c826cd14afaafc7.

```sh
lake exe cache get
bash check.sh
```

The script compiles the modules in modules.txt in order using one Lean thread. It overwrites the local build and verification logs. Large exact integer reductions in BatchCert and TailCert are resource intensive. Allow sufficient time and memory, preferably a machine with 24 GiB RAM or more. The distributed source bundle contains no compiled Lean modules. The archived logs can be read without installing Lean.

## Audit

Audit.lean prints the definitions, theorem signatures, and axioms. targets.txt records the two final results and fourteen intermediate results. Replay.lean collects their transitive dependencies from the imported environment. It rejects unsafe and partial declarations in that closure, rejects axioms outside propext, Classical.choice and Quot.sound, and uses Lean's own kernel to replay the declarations from an empty environment with trust level zero. Equality is replayed first, then the primitive quotient command is installed once. The check compares the resulting types and proof terms of the targets to those imported. This is a kernel replay using Lean's implementation. Independent verification with a second kernel implementation has not been done.

After compiling, run just the audit with `lake env bash verify.sh`. The main logs are logs/types.txt and logs/replay.txt. The checks directory of the full bundle reproduces the separate calculations for the PDF. No Python or C++ computation is imported into the Lean proof.

## Proof map

- SmallSix.lean and QProof/Rectangles.lean give direct proofs for short side at most six.
- Sylvester.lean proves the needed Gaussian unimodality by a raising operator. QProof/Gauss.lean and QProof/Center.lean reduce the rest to the central second differences.
- Batch.lean, BatchCert.lean and Packed.lean check the finite square through 99, proving the packed-digit computation respects the defining recurrence. The mass bound is checked in Lean.
- DKFourier.lean, PhaseBase.lean, Phase.lean, Amplitude.lean, PhaseLower.lean and DK72/TailMain.lean give the Fourier identity and inner arc estimate.
- BoxDeriv.lean, Major.lean, Factorization.lean, Geometric.lean and BoxNorm.lean bound the polynomial on the unit circle. TailIntegral.lean, TailIntegrated.lean and Outer.lean turn this into an outer arc bound. The files beginning QProof/Tail give a rational estimate uniform in both sides.
- Large.lean joins the two arcs. Main.lean closes the cases.

This is AI-generated research material prepared with OpenAI Codex. No claim of priority or independent human peer review is made.
