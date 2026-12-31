# Mathematical Research

[한국어 안내](README.ko.md) · [Reproduction guide](problems/README.md) · [Downloads](downloads/README.md) · [Prior work and scope](PRIOR-WORK.md#english)

Number theory, partitions, hypergeometric series, mathematical physics and formal proofs in Lean 4

## Problems

Open a problem for the statement, proof method, source references and Lean entry points. The two hook inequalities share manuscript F. Manuscripts C–E and G–K each cover one problem. The remaining PDFs are reading editions of manuscripts A and B. Each ZIP includes the proof, LaTeX, Lean project and replay record for that entry.

| Problem | Result | Lean | Files |
| --- | --- | --- | --- |
| [Andrews–Chan–Kim–Osburn · (4.5)](problems/acko-4-5/) | For $k\ge1$, $A_k(n)=B_k(n)=0$ for $0\le n<2k-1$ and $A_k(n)>B_k(n)$ for $n\ge2k-1$ | [From the two generating series](problems/acko-4-5/verification.txt) | [PDF](problems/acko-4-5/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/acko-4-5/acko-4-5.zip) |
| [Maity–Saikia–Talukdar · Conjecture 8.7](problems/maity-saikia-talukdar-8-7/) | $t(3528n+B)\equiv0\pmod{512}$, $B\in\{1365,2373,2877\}$ | [Full, from the count](problems/maity-saikia-talukdar-8-7/verification.txt) | [PDF](problems/maity-saikia-talukdar-8-7/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/maity-saikia-talukdar-8-7/maity-saikia-talukdar-8-7.zip) |
| [Kalita–Saikia · Conjecture 6.1](problems/kalita-saikia-6-1/) | $M_k(4N)-M_k(N)$ modulo 32 for $N\equiv3,5\pmod8$ and modulo 128 for $N\equiv5\pmod8$, $4\mid k$ | [From the generating product](problems/kalita-saikia-6-1/verification.txt) | [PDF](problems/kalita-saikia-6-1/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/kalita-saikia-6-1/kalita-saikia-6-1.zip) |
| [Guillaume Lang · Conjecture VI](problems/lang-conjecture-vi/) | Sign alternation fails at $n=12$ for Lieb–Liniger pressure polynomials | [Finite arithmetic](problems/lang-conjecture-vi/lean/) | [PDF](problems/lang-conjecture-vi/lang-vi.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/lang-conjecture-vi/lang-conjecture-vi.zip) |
| [He–Li–Yang · A₃ symbols](problems/a3-symbols/) | Dimension in every weight with physical first entries | [Full](problems/a3-symbols/lean/replay.txt) | [PDF](problems/a3-symbols/a3.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/a3-symbols/a3-symbols.zip) |
| [Rogers–Ramanujan · Hook bias](problems/hook-bias/#rogers-ramanujan) | For fixed $t\ge 3$ and all large $n$, $r_{1,t}(n)<r_{2,t}(n)$ | [Assumes one-hook limit](problems/hook-bias/lean/replay.txt) | [PDF](problems/hook-bias/paper/HookBias.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias.zip) |
| [Little Göllnitz · Hook bias](problems/hook-bias/#little-göllnitz) | For fixed $t\ge 3$ and all large $n$, $g_{1,t}(n)<g_{2,t}(n)$ | [Assumes one-hook limit](problems/hook-bias/lean/replay.txt) | [PDF](problems/hook-bias/paper/HookBias.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias.zip) |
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
| [Guo–Schlosser · Fourth power](problems/guo-schlosser-fourth-power/) | Both truncations modulo $\Phi_n(q)^4$ and the prime specialization modulo $p^4$ | [Full](problems/guo-schlosser-fourth-power/verification.txt) | [PDF](problems/guo-schlosser-fourth-power/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-fourth-power/guo-schlosser-fourth-power.zip) |

In (4.5), $A_k(n)$ and $B_k(n)$ are defined by the two generating series. Counting each forbidden part size only once when the exclusions coincide changes the result. Under that interpretation the [difference between the counts](problems/acko-4-5/strings.txt) is $-5$ at $k=1$, $n=45$.

[Proposition 5.3 of manuscript B](finite-congruences/paper/main.pdf#page=14) compares the weight-three identity with the primitive fourth-root component of a numerical relation reported by Singer and Zhao. [Lean proves the comparison](finite-congruences/lean/Four/SZMain.lean), the identity in the primitive component, [existence of a root](finite-congruences/lean/Four/SZField.lean) and the [regular formula at 7](finite-congruences/lean/Four/SZDelta.lean). The [integer certificate](finite-congruences/check/singer_jha.py) also checks the minor.

**Full** covers the main statement under its stated hypotheses. The log links show the exact types and assumptions.

For prime $n$, the Guo–Schlosser modulus $[n]\Phi_n(q)^3$ equals $\Phi_n(q)^4$. For composite $n$, the extra factor $[n]/\Phi_n(q)$ can fail even though the fourth power divides the reduced numerator.

## Manuscripts

**A · Jha’s series for π⁴ and its companion congruence**
[PDF](paper/jha-equation-9.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/) · [Second proof](secondary/) · [Current package](downloads/jha/jha-complete.zip) · [v1.1.0](downloads/v1.1.0/) · [v1.0.0](downloads/v1.0.0/)

**B · Cyclotomic congruences, prime-power truncations and colored harmonic sums**
[PDF](finite-congruences/paper/main.pdf) · [LaTeX](finite-congruences/paper/main.tex) · [Lean](finite-congruences/lean/) · [Prime-power proof](problems/jha-prime-powers/lean/) · [Exact calculations](finite-congruences/check/) · [한국어 안내](finite-congruences/README.md)

**C · Monotonicity of overpartitions with parts between n and 2n−1**
[PDF](problems/dousse-kim-4-4/proof.pdf) · [LaTeX](problems/dousse-kim-4-4/proof.tex) · [Lean](dousse-kim/lean/) · [Kernel replay](problems/dousse-kim-4-4/verification.txt)

**D · Unimodality of the overpartition Gaussian polynomial**
[PDF](problems/dousse-kim-7-2/paper/DK72.pdf) · [한국어 해설](problems/dousse-kim-7-2/paper/DK72-ko.pdf) · [LaTeX](problems/dousse-kim-7-2/paper/DK72.tex) · [Lean](problems/dousse-kim-7-2/Lean/) · [Kernel replay](problems/dousse-kim-7-2/Lean/logs/replay.txt)

**E · Four leading Laurent coefficients of the massless on-shell ladder box at arbitrary loop order**
[PDF](problems/ladder-box/ladder.pdf) · [LaTeX](problems/ladder-box/ladder.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ladder-box/ladder-arxiv.zip) · [Lean](problems/ladder-box/lean/) · [Kernel replay](problems/ladder-box/lean/replay.txt)

**F · Fixed-length hook biases for the first Rogers–Ramanujan and little Göllnitz identities**
[PDF](problems/hook-bias/paper/HookBias.pdf) · [LaTeX](problems/hook-bias/paper/main.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias-arxiv.zip) · [Lean](problems/hook-bias/lean/) · [Kernel replay](problems/hook-bias/lean/replay.txt) · [Verification scope](problems/hook-bias/#proof-and-verification)

**G · Counting integrable A₃ symbols with the penta-ladder first entries**
[PDF](problems/a3-symbols/a3.pdf) · [LaTeX](problems/a3-symbols/a3.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/a3-symbols/a3-arxiv.zip) · [Lean](problems/a3-symbols/lean/) · [Kernel replay](problems/a3-symbols/lean/replay.txt) · [한국어 해설](problems/a3-symbols/README.ko.md)

**H · A counterexample to the sign assertion in Lang’s pressure conjecture**
[PDF](problems/lang-conjecture-vi/lang-vi.pdf) · [LaTeX](problems/lang-conjecture-vi/lang-vi.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/lang-conjecture-vi/lang-vi-arxiv.zip) · [Lean](problems/lang-conjecture-vi/lean/) · [Exact coefficients](problems/lang-conjecture-vi/checks/results.txt) · [Kernel replay](problems/lang-conjecture-vi/lean/replay.txt) · [한국어 해설](problems/lang-conjecture-vi/README.ko.md)

**I · Comparing the parity bias of missing integers at $N$ and $4N$ in overpartition tuples**
[PDF](problems/kalita-saikia-6-1/proof.pdf) · [LaTeX](problems/kalita-saikia-6-1/proof.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/kalita-saikia-6-1/kalita-saikia-arxiv.zip) · [Lean](problems/kalita-saikia-6-1/lean/) · [Kernel replay](problems/kalita-saikia-6-1/verification.txt)

**J · Three congruences modulo 512 for overpartitions with restricted odd differences**
[PDF](problems/maity-saikia-talukdar-8-7/proof.pdf) · [LaTeX](problems/maity-saikia-talukdar-8-7/proof.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/maity-saikia-talukdar-8-7/mst87-arxiv.zip) · [Lean](problems/maity-saikia-talukdar-8-7/lean/) · [Kernel replay](problems/maity-saikia-talukdar-8-7/verification.txt) · [한국어 해설](problems/maity-saikia-talukdar-8-7/README.ko.md)

**K · A positive expansion for the Andrews–Chan–Kim–Osburn overpartition series**
[PDF](problems/acko-4-5/proof.pdf) · [LaTeX](problems/acko-4-5/proof.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/acko-4-5/acko-arxiv.zip) · [Lean](problems/acko-4-5/lean/) · [Kernel replay](problems/acko-4-5/verification.txt) · [한국어 해설](problems/acko-4-5/README.ko.md)

## Research notes

**[Central insertion for quarter-turn symmetric N-queens solutions](problems/n-queens-insertion/)** · Jeongmu Ryu

An exact test for insertion on every even-order symmetric solution, with a counterexample at order twelve and a separate solution of order thirteen.

[PDF](problems/n-queens-insertion/proof.pdf) · [LaTeX](problems/n-queens-insertion/proof.tex) · [Lean](problems/n-queens-insertion/lean/QueensInsertion.lean) · [Kernel replay](problems/n-queens-insertion/verification.txt) · [한국어 해설](problems/n-queens-insertion/README.ko.md) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-insertion/n-queens-insertion.zip)

**[Quarter-turn symmetric N-queens solutions by central insertion](problems/n-queens-universal/)** · Jeongmu Ryu

For every $k\ge4$ a symmetric solution of order $4k$ survives central insertion. Together with the separate orders 12 and 13 this gives existence for every $n\ge12$ congruent to 0 or 1 modulo 4.

[PDF](problems/n-queens-universal/proof.pdf) · [LaTeX](problems/n-queens-universal/proof.tex) · [Lean](problems/n-queens-universal/lean/Universal.lean) · [Kernel replay](problems/n-queens-universal/verification.txt) · [한국어 해설](problems/n-queens-universal/README.ko.md) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-universal/n-queens-universal.zip)

**[The exponential growth of quarter-turn symmetric n-queens configurations](problems/n-queens-growth/)** · Jeongmu Ryu

For both $n=4k$ and $n=4k+1$, the normalized roots of the symmetric count and its quotient by $2^k$ converge to a grid constant and half that constant. Lean verifies the rational bounds for Hexagon Problem 18(2). The comparison with ordinary queens uses Simkin’s results.

[PDF](problems/n-queens-growth/proof.pdf) · [LaTeX](problems/n-queens-growth/main.tex) · [Lean](problems/n-queens-growth/lean/Main.lean) · [Kernel replay](problems/n-queens-growth/lean/verification.txt) · [한국어 해설](problems/n-queens-growth/README.ko.md) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-growth/n-queens-growth.zip)

**[Logarithmic error near an edge midpoint of the quartic K3 SYZ base](problems/k3-midpoint/)**

Lean proves the coefficient $-1/(2\pi)$ for a three-point difference of the extension error. Two points lie off the grid. The single-point limit remains open.

[English paper](problems/k3-midpoint/K3-midpoint-v3-en.pdf) · [Korean report](problems/k3-midpoint/K3-midpoint-v3.pdf) · [Lean](problems/k3-midpoint/K3Lean/K3/Extension.lean) · [Kernel replay](problems/k3-midpoint/K3Lean/audit/status.txt) · [한국어 해설](problems/k3-midpoint/K3Lean/README.ko.md) · [Bilingual sources](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3-bilingual-source.zip) · [Kernel ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3.zip)

## Mirror symmetry and Lean 4

[Six research drafts](problems/mirror-periods/) · [Zero-mutable triangles](problems/mirror-periods/paper/triangles.pdf) · [Korean survey](problems/mirror-periods/survey/README.ko.md) · [Verification](problems/mirror-periods/lean/audit/status.txt)

## Verify one result

The [combined kernel report](verification/) covers the twelve Lean projects for manuscripts A–K. It includes the checked statements, source hashes, replay commands and remaining mathematical hypotheses. Each N-queens note has its own Lean 4.19.0 replay.

With Git, Bash and [elan](https://github.com/leanprover/elan) installed, run the following from the repository root to check Ni’s Conjecture 3.1.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh ni-3-1
~~~

Manuscripts A–K use twelve Lean projects, all pinned to Lean and Mathlib 4.24.0. The prime-power proof has a dedicated [project and replay](problems/jha-prime-powers/lean/). The [verification guide](problems/README.md) explains the kernel replay, local builds and checksums.

## Authorship and review

Jeongmu RYU requested the investigations. OpenAI Codex developed the mathematical arguments, wrote the manuscripts, and produced the Lean proofs and verification scripts. The papers and their reading editions are research drafts. Kernel checks do not establish priority or independent peer review.
