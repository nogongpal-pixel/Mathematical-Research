[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Jha §10 (4) · Prime powers

**Partially checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-prime-powers/jha-prime-powers.zip) · [Kernel log](verification.txt)

## Result

Write $S_i(N)$ for the sum of the first $N$ terms of the indicated series. For prime $p>5$, integer $r\ge 1$ and Bernoulli number $B_{p-3}$ put $b=7p^3B_{p-3}/6$. The manuscript gives

$$
p^{-2r}\big(S_7(p^r),S_8(p^r),S_9(p^r)\big)
\equiv (1-b,13-b,3+3b)\pmod{p^4}.
$$

Jha asks about series VII. The same block argument treats the two other series.

**Lean scope.** The finite row reductions hold for every positive length. The transfer to all $r$ requires initial congruences, identifications of residues, scaling and valuation estimates, short products and two harmonic congruences. The Bernoulli residue enters through the initial congruences.

**한국어** · 세 유한합의 변환은 검증했습니다. 소수 거듭제곱으로 확장하는 정리는 초기 합동식과 항별 계산, 조화합 등을 가정합니다.

## Sources

- [Original question · Jha §10 (4)](https://doi.org/10.5281/zenodo.24769400)
- [Manuscript B · Theorem 4.1, pp. 7–11](../../finite-congruences/paper/main.pdf) · [Relevant LaTeX](../../finite-congruences/paper/main.tex#L437-L781)
- [`Four.Tower.finite_rows`](../../finite-congruences/lean/Four/TowerExtra.lean#L286)
- [`Four.Tower.factorial_towers`](../../finite-congruences/lean/Four/TowerExtra.lean#L359)

[Direct binomial checks](../../finite-congruences/check/towers.py) · [Row and valuation definitions](../../finite-congruences/lean/Four/Tower.lean)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh jha-prime-powers
~~~

If you downloaded the [standalone package](jha-prime-powers.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
