[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Ni · Conjecture 3.1

**Fully checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ni-3-1/ni-3-1.zip) · [Kernel log](verification.txt)

## Result

Let $n=2m+1\ge 3$, $Q=q^2$ and $(a)_k=\prod_{j=0}^{k-1}(1-aQ^j)$. If $n\equiv3\pmod4$, then

$$
\sum_{i,j=0}^m\frac{(q)_{i+j}(q)_i(q)_j(-q)_j Q^{i+j}}
{(Q)_i^2(Q)_j^2(-Q)_j}\equiv0\pmod{\Phi_n(q)^2}.
$$

A row recurrence turns the double sum into a product. The terminating Watson factor satisfies a two-step recurrence.

**Lean scope.** The quotient-ring theorem checks the original sum. Clearing the denominators gives a separate divisibility statement over the integers. The companion evaluation when $n\equiv1\pmod4$ is also verified.

**한국어** · $n\equiv3\pmod4$인 모든 경우에 원래 합의 소멸과 분모를 제거한 정수 다항식의 가분성을 검증했습니다. 다른 홀수 잉여류의 값도 검증했습니다.

## Sources

- [Original question · Ni, arXiv:2607.04583v2, Conjecture 3.1](https://arxiv.org/abs/2607.04583v2)
- [Manuscript B · Theorem 2.1, pp. 1–3](../../finite-congruences/paper/main.pdf) · [Relevant LaTeX](../../finite-congruences/paper/main.tex#L71-L188)
- [`Four.Ni.ni_conjecture`](../../finite-congruences/lean/Four/NiPoly.lean#L62)
- [`Four.Ni.ni_3_1`](../../finite-congruences/lean/Four/NiPoly.lean#L139)
- [`Four.Ni.ni_even`](../../finite-congruences/lean/Four/NiEven.lean#L8)

[Polynomial checks](../../finite-congruences/check/ni.py) · [Watson recurrence](../../finite-congruences/lean/Four/Watson.lean)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh ni-3-1
~~~

If you downloaded the [standalone package](ni-3-1.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
