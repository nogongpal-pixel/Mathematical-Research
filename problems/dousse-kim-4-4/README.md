[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Dousse–Kim · Conjecture 4.4

**Fully checked in Lean** · [Paper](proof.pdf) · [LaTeX](proof.tex) · [Complete ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/dousse-kim-4-4/dousse-kim-4-4.zip) · [Kernel log](verification.txt)

## Result

For every integer $n\ge 1$, all coefficients of the following formal power series are nonnegative.

$$
(1-q)\prod_{j=n}^{2n-1}\frac{1+q^j}{1-q^j}+q.
$$

Equivalently, the number of overpartitions of $d$ with parts between $n$ and $2n-1$ is nondecreasing for $d\ge 1$. Each part size that occurs has two choices for its first occurrence.

The proof uses a finite Durfee dissection. For even $n\ge4$ the ordinary partition series has a negative first difference at degree $3n+1$. The lower bound in Proposition 4.1 retains that term. Two shifts of a product over distinct parts then compensate for it.

**Lean scope.** Theorem `DK.dousse_kim_4_4` gives the coefficient inequality over integer formal power series for every positive $n$ and every degree. It requires no external mathematical hypotheses. The generating function interpretation in terms of overpartitions is explained in the paper. The replay checked 7,928 declarations at trust level zero with only `propext`, `Classical.choice` and `Quot.sound`.

**한국어** · 모든 양의 정수 $n$과 모든 차수에서 원래 추측의 계수 부등식을 Lean으로 증명했습니다. 짝수일 때 발생하는 음의 항을 처리하는 과정까지 검증했습니다. 분할의 개수로 해석하는 부분은 논문 1절에서 설명합니다.

## Sources

- [Dousse and Kim, Conjecture 4.4, p. 10](https://arxiv.org/pdf/1701.07915v2#page=10)
- [Prellberg and Stanton, Proof of a monotonicity conjecture](https://doi.org/10.1016/S0097-3165%2803%2900056-6)
- [Munagi and Ngubane, Conjecture 1.3](https://doi.org/10.33039/ami.2023.10.001)
- [Lean theorem](../../dousse-kim/lean/DK.lean) · [Project guide](../../dousse-kim/README.md) · [Audit](Audit.lean)

## Reproduce from the repository root

```sh
(cd dousse-kim/lean && lake exe cache get)
bash problems/check.sh dousse-kim-4-4
```

For the archive, follow its README. The PDF is a research draft. The author requested the work. OpenAI Codex developed the mathematical argument, drafted the paper, wrote the Lean code and ran the checks. No claim of priority or independent peer review is made.
