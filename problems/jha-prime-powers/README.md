[All problems](../README.md) · [한국어 목차](../../README.ko.md)

# Jha §10 (4) · Prime powers

[Paper (PDF)](proof.pdf) · [LaTeX](proof.tex) · [Proof notes](proof-notes.md) · [Lean theorem](lean/PPJhaPrimePowers.lean) · [Kernel record](verification.txt) · [Standalone ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-prime-powers/jha-prime-powers.zip)

## Result

Let $S_i(N)$ denote the sum of the first $N$ terms of Guillera series $i$, indexed from $0$ through $N-1$. For every prime $p>5$ and every integer $r\ge1$, set $b=\tfrac76p^3B_{p-3}$. Then

$$
\bigl(S_7(p^r),S_8(p^r),S_9(p^r)\bigr)
\equiv p^{2r}\bigl(1-b,\;13-b,\;3+3b\bigr)\pmod{p^{2r+4}}.
$$

Jha asks for the prime-power pattern for VII in §10 (4). VIII and IX are companion results of this manuscript. The three prime-level evaluations appear as Theorems 4.1, 6.2 and 6.1 in Jha's preprint. [Original question and prime-level formulas](https://doi.org/10.5281/zenodo.24769400)

[Jha's follow-up, Theorem B](https://doi.org/10.5281/zenodo.24817103) gives a cyclotomic congruence for VII. Corollary 2 states its specialization at a prime. The paper here explains why the same limit at $N=p^r$ yields precision $p^{2r+3}$. The Bernoulli correction in Theorem 4.1 determines one further digit for VII.

For each series the proof establishes $S_i(p^r)\equiv p^{2(r-1)}S_i(p)\pmod{p^{2r+4}}$. It evaluates the initial sums using finite Pfaff–Saalschütz identities, harmonic sums and a cubic inverse-binomial congruence. The final theorem combines these results for the original rational sums. [Formal statement](lean/PPJhaPrimePowers.lean) · [Derivation of the Bernoulli coefficients](proof-notes.md)

**한국어** · Jha가 직접 제시한 VII와 동반식 VIII·IX를 모두 증명했다. $r=1$의 베르누이 계수와 모든 $r\ge1$에 대한 확장을 각각 Lean으로 증명한 뒤 세 합동식을 한 정리로 결합했다. VII에 대한 후속 논문의 정리 B와 $p^{2r+4}$까지의 결과를 비교하는 문단은 본문에 별도로 실었다.

## Kernel verification

The package pins Lean and Mathlib to version 4.24.0. The replay starts with an empty Lean kernel at trust level zero and checks the selected theorems and their transitive dependencies. The audit admits the standard Lean axioms propext, Classical.choice and Quot.sound. The log lists the exact statements and the replay results. [Audit](lean/Audit.lean) · [Kernel record](verification.txt) · [Upstream source credits](lean/NOTICE.md)

From the repository root, with elan, Git and Bash installed, run

~~~sh
(cd problems/jha-prime-powers/lean && lake exe cache get)
bash problems/check.sh jha-prime-powers
~~~

From an extracted ZIP, run

~~~sh
sha256sum -c SHA256SUMS.txt
(cd lean && lake exe cache get)
bash check.sh
~~~

The author requested this investigation. OpenAI Codex produced the research draft and Lean formalization. The PDF includes the authorship disclosure.
