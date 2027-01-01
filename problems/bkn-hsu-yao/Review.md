# Proof and replay review

**Model ID:** GPT-6 (exact ID unavailable)

## Checkpoint

The proof snapshot is [6e62189](https://github.com/nogongpal-pixel/Mathematical-Research/tree/6e6218925fbb435234959a0630fa91cc28bd5c76/problems/bkn-hsu-yao). The source contract is [TARGET.md](TARGET.md). The scope here is Hsu–Yao 2607.28507v2. The named Getz et al. conjecture with the same number concerns a different question. The research is a draft. No external peer review or priority check is claimed.

## What was checked

The central-twist argument was reconstructed from the dual weights, normal monoid construction, shell integrals and Laurent support. A separate model review checked the calculation against HY §§2.3–2.4, 2.9–2.10, 4.3 and 7. The two sign conventions for Iwasawa coordinates agree after the change of unipotent variables. The two extremal exponents are primitive because their degree is one. Their multiplicities are each one even though the central weight occurs twice. The proof uses the exact minimal torus test and ordinary torus local factors. It does not infer failure from the mere presence of two different highest weights.

The rank-one, product and spherical arguments received separate model review with the external inputs in the files. In particular, the rank-one proof loses a congruence level in the Fourier support estimate, the product proof uses a single Laurent variable for flatness, and the spherical proof uses stabilizer weights on chamber walls. The character-cut calculation and explicit shell sum received a second comparison to the Lean types. The final scalar-test reduction was self-reviewed. These reviews are mathematical checks by AI agents in the same session. They cannot certify a claim beyond the formal statements.

The primary sources were checked from the versioned PDFs. The SHA-256 for HY is in TARGET.md and the one for Haines–Kottwitz–Prasad is in [Spherical.md](Spherical.md). Neither source PDF is redistributed. Results cited as analytic inputs were used at their stated scope and have not been re-proved here.

## Kernel boundary

Run `bash lean/verify.sh` with Lean 4.24.0. The script compiles into a fresh directory, with warnings treated as errors. The last lines of [verification.txt](lean/verification.txt) give source hashes. The roots of the replay are the explicit theorem arguments in [verify.sh](lean/verify.sh). The closure includes used declarations from Init. It excludes unreferenced declarations and the metaprogram conducting the replay. No project axioms or standard logical axioms occur in this closure. There is no reliance on testing finitely many values of the degree.

As a negative control, in a disposable copy the proof term of `BKN.Scalars.unitVolume` was replaced in the replay table by the numeral zero. Replay exited with status 1 and a kernel declaration type mismatch at exactly that theorem. The checked source contains no such replacement.

| Statement | Formal input and conclusion | External bridge |
| --- | --- | --- |
| `BKN.Scalars.twoRays` | Operations satisfying the listed scalar laws and commutation. For the explicit shell sum neither the original nor the eight-factor product has bounded central degree. | Identify the test integral with the sum over complex scalars, derive the two local factors, use uniqueness of Laurent coefficients. |
| `BKN.Scalars.noTwist` | An abstract volume and a nonnegative-sector coefficient formula suffice for the same obstruction. | This alternative abstract statement assumes the expansion. The preceding theorem eliminates that assumption for the explicit sum. |
| `BKN.Pivot.Difference.pivot` | Row-wise finite support after the specified factors implies eventual vanishing of the indicated finite differences in each row. | Mellin inversion, the polynomial description, uniformity over compact levels and recovery from row integrals. |
| `BKN.Slice.Coeff.preserve` | For an array with lower-bounded height, finite support after the source factors implies finite support after cutting one row and using the target factors. The zero-height factors must agree. | Interpret the arrays, the height and the coefficient shifts in the actual local factors and the cut integral. |

## Remaining obligations

For 1.6, a complete formal disproof must supply the local-field and representation-theoretic dictionary in [CentralTwist.md](CentralTwist.md). In particular the next bridge is the change of variables and evaluation of the two additive Haar integrals in the last section. A failure of a different Euler normalization would not disprove the version requested here.

For 1.5, Cartan slices do not account for arbitrary compact types, and regular group characters alone cannot distinguish matrix entries. The next test in [Reduction.md](Reduction.md) separates the two issues. A general proof needs to handle the cut inside the unipotent integration, including ramified strata, and subsequently all groups and fields outside the split characteristic-zero reduction. None of the current routes establishes that step.
