# Mathematical Research

[한국어 안내](README.ko.md) · [Reproduction guide](problems/README.md) · [Downloads](downloads/README.md)

Number theory, partitions, hypergeometric series, mathematical physics and formal proofs in Lean 4

## Problems

Open a problem for the statement, proof method, source references and Lean entry points. The ladder-box and Dousse–Kim entries contain standalone manuscripts. The remaining PDFs are reading editions of manuscripts A and B. Each ZIP includes the proof, LaTeX, Lean project and replay record for that entry.

| Problem | Result | Lean | Files |
| --- | --- | --- | --- |
| [Feynman ladder box · (A.3)–(A.6)](problems/ladder-box/) | Four Laurent coefficients for every positive loop count, starting from the Schwinger integral | [Full](problems/ladder-box/lean/statements.txt) | [PDF](problems/ladder-box/ladder.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ladder-box/ladder-box.zip) |
| [Dousse–Kim · Conjecture 7.2](problems/dousse-kim-7-2/) | Unimodality of the overpartition Gaussian polynomial at $t=1$ | [Full](problems/dousse-kim-7-2/Lean/logs/replay.txt) | [PDF](problems/dousse-kim-7-2/paper/DK72.pdf) · [한국어 해설](problems/dousse-kim-7-2/paper/DK72-ko.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/dousse-kim-7-2/dousse-kim-7-2.zip) |
| [Dousse–Kim · Conjecture 4.4](problems/dousse-kim-4-4/) | Monotonicity of overpartitions with parts in $[n,2n-1]$ | [Full](problems/dousse-kim-4-4/verification.txt) | [PDF](problems/dousse-kim-4-4/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/dousse-kim-4-4/dousse-kim-4-4.zip) |
| [Jha · Conjecture 9.5](problems/jha-9-5/) | Half-length sum modulo a prime | [Full](problems/jha-9-5/verification.txt) | [PDF](problems/jha-9-5/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-9-5/jha-9-5.zip) |
| [Jha · Equation (9)](problems/jha-equation-9/) | A series for $\pi^4$ | [Full](problems/jha-equation-9/verification.txt) | [PDF](problems/jha-equation-9/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-equation-9/jha-equation-9.zip) |
| [Jha §10 (3) · Weight three](problems/jha-weight-three/) | A level-four identity for primes $p>7$, $p\equiv3\pmod4$ | [Full](problems/jha-weight-three/verification.txt) | [PDF](problems/jha-weight-three/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-three/jha-weight-three.zip) |
| [Jha §10 (3) · Weight four](problems/jha-weight-four/) | Three identities for every prime $p>5$ and projected rank gains of 1 and 2 | [Full](problems/jha-weight-four/verification.txt) | [PDF](problems/jha-weight-four/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-four/jha-weight-four.zip) |
| [Jha §10 (4) · Prime powers](problems/jha-prime-powers/) | Truncations of Guillera series VII, VIII and IX | [Full](problems/jha-prime-powers/verification.txt) | [PDF](problems/jha-prime-powers/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-prime-powers/jha-prime-powers.zip) |
| [Ni · Conjecture 3.1](problems/ni-3-1/) | A truncated Appell double sum modulo a cyclotomic square | [Full](problems/ni-3-1/verification.txt) | [PDF](problems/ni-3-1/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ni-3-1/ni-3-1.zip) |
| [Guo–Schlosser · Conjecture 3](problems/guo-schlosser-3/) | Counterexamples at $n=12$ and $27$ for both bounds | [Counterexamples](problems/guo-schlosser-3/verification.txt) | [PDF](problems/guo-schlosser-3/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-3/guo-schlosser-3.zip) |
| [Guo–Schlosser · Fourth power](problems/guo-schlosser-fourth-power/) | Vanishing modulo $\Phi_n(q)^4$ at primitive roots | [Partial](problems/guo-schlosser-fourth-power/verification.txt) | [PDF](problems/guo-schlosser-fourth-power/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-fourth-power/guo-schlosser-fourth-power.zip) |

**Full** covers the main statement under its stated hypotheses. **Partial** means the checked theorem requires mathematical inputs still proved only in the manuscript or by a separate calculation. The log links show the exact types and assumptions.

The two Guo–Schlosser entries concern different factors. At composite $n$, divisibility by the fourth power of the cyclotomic polynomial at primitive roots can hold even when the additional factor $[n]$ fails.

## Manuscripts

**A · Jha’s series for π⁴ and its companion congruence**
[PDF](paper/jha-equation-9.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/) · [Second proof](secondary/) · [Current package](downloads/jha/jha-complete.zip) · [v1.1.0](https://github.com/nogongpal-pixel/Mathematical-Research/releases/tag/v1.1.0) · [v1.0.0](https://github.com/nogongpal-pixel/Mathematical-Research/releases/tag/v1.0.0)

**B · Cyclotomic congruences, prime-power truncations and colored harmonic sums**
[PDF](finite-congruences/paper/main.pdf) · [LaTeX](finite-congruences/paper/main.tex) · [Lean](finite-congruences/lean/) · [Prime-power proof](problems/jha-prime-powers/lean/) · [Exact calculations](finite-congruences/check/) · [한국어 안내](finite-congruences/README.md)

**C · Monotonicity of overpartitions with parts between n and 2n−1**
[PDF](problems/dousse-kim-4-4/proof.pdf) · [LaTeX](problems/dousse-kim-4-4/proof.tex) · [Lean](dousse-kim/lean/) · [Kernel replay](problems/dousse-kim-4-4/verification.txt)

**D · Unimodality of the overpartition Gaussian polynomial**
[PDF](problems/dousse-kim-7-2/paper/DK72.pdf) · [한국어 해설](problems/dousse-kim-7-2/paper/DK72-ko.pdf) · [LaTeX](problems/dousse-kim-7-2/paper/DK72.tex) · [Lean](problems/dousse-kim-7-2/Lean/) · [Kernel replay](problems/dousse-kim-7-2/Lean/logs/replay.txt)

**E · Four leading Laurent coefficients of the massless on-shell ladder box at arbitrary loop order**
[PDF](problems/ladder-box/ladder.pdf) · [LaTeX](problems/ladder-box/ladder.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ladder-box/ladder-arxiv.zip) · [Lean](problems/ladder-box/lean/) · [Kernel replay](problems/ladder-box/lean/replay.txt)

## Verify one result

With Git, Bash and [elan](https://github.com/leanprover/elan) installed, run the following from the repository root to check Ni’s Conjecture 3.1.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh ni-3-1
~~~

The five manuscripts use six Lean projects, all pinned to Lean and Mathlib 4.24.0. The prime-power proof has a dedicated [project and replay](problems/jha-prime-powers/lean/). The [verification guide](problems/README.md) explains the kernel replay, local builds and checksums.

## Authorship and review

The author requested the investigations. OpenAI Codex developed the mathematical arguments, wrote the manuscripts, and produced the Lean proofs and verification scripts. The papers and their reading editions are research drafts. Kernel checks do not establish priority or independent peer review.
