# Kalita–Saikia Conjecture 6.1

[Paper (PDF)](proof.pdf) · [LaTeX](proof.tex) · [arXiv source ZIP](kalita-saikia-arxiv.zip) · [Complete ZIP](kalita-saikia-6-1.zip) · [Lean statements](lean/KS/Main.lean) · [Replay log](verification.txt)

**Research draft · 23 December 2026**

[Kalita and Saikia, Conjecture 6.1, p. 12](https://arxiv.org/pdf/2612.30858v1#page=12) compares the signed counts of overpartition tuples at $N$ and $4N$. Both assertions follow from Theorem 1.1 of the paper here. The proof is uniform in the positive integers $k,N$.

## Result

Let $M_k(n)$ be the number of overpartition $k$-tuples of size $n$ with an even total number of missing integers minus the number with an odd total. Let $\tau(N)$ count the positive divisors of $N$. Write $\Delta_k(N)=M_k(4N)-M_k(N)$.

| Hypotheses | Conclusion | Lean theorem in namespace `KS` |
| --- | --- | --- |
| $N\equiv3\pmod8$, all $k$ | $\Delta_k(N)\equiv8\tau(N)\binom{k}{3}\pmod{32}$ | `residue_three` |
| $N\equiv5\pmod8$, all $k$ | $\Delta_k(N)\equiv8\tau(N)\binom{k}{2}\pmod{32}$ | `residue_five` |
| $N\equiv5\pmod8$, $4\mid k$ | $\Delta_k(N)\equiv0\pmod{128}$ | `multiple_four` |

The original first assertion assumes $k\equiv1\pmod4$ and $N\equiv3,5\pmod8$. The second assumes $k\equiv4\pmod8$ and $N\equiv5\pmod8$. The exact statements are `KS.conjecture_A`, `KS.conjecture_B` and their conjunction `KS.conjecture_6_1`. For comparison, $(k,N)=(3,3)$ and $(2,5)$ both give a difference of $16$ modulo $32$.

The proof first matches the even square indices in a mixed divisor sum at $4N$ with the square indices at $N$. Swapping two coordinates twice accounts for the leftover odd indices. A transformation of four squares then supplies the extra precision for $4\mid k$. See the paper for the contributions of Kalita–Saikia, Sarmah–Kalita, Zagier, Jackson and others, and the [literature comparison](../../PRIOR-WORK.md#english) for the scope of the search. Priority is unconfirmed.

## Formal scope and reproduction

Following [equation (1.1), p. 2](https://arxiv.org/pdf/2612.30858v1#page=2), the Lean definition uses

$$
M_k(n)=[q^n]\left(\prod_{j=1}^{n}\frac{1+3q^j}{1+q^j}\right)^k.
$$

[`term_spec`](lean/KS/ProdFactor.lean) identifies the factors by clearing the denominator. [`M_eq`](lean/KS/Main.lean) proves stabilization. The [theta factorization](lean/KS/ProdGauss.lean), binary representation counts, mixed sum and four-square argument are proved in Lean. The derivation of the product from the signed enumeration in Section 1 is a paper proof. The Lean project starts at the product.

Install Lean with elan and use Bash on Linux. From the extracted complete ZIP or this directory, run

```bash
(cd lean && lake exe cache get)
bash lean/check.sh
```

The [checker](lean/check.sh) builds the pinned Lean 4.24.0 project, checks the [statements and axioms](lean/Audit.lean) and runs [Replay.lean](lean/Replay.lean) at trust level zero. The recorded run checked [17 targets](lean/targets.txt) with a shared closure of 8,978 declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The ZIP contains the source and dependency manifest. An initial dependency download requires network access. To build the paper, run `pdflatex proof.tex` twice.

## 한국어 요약

Kalita–Saikia 추측 6.1의 두 명제를 모두 증명했다. $N\equiv3,5\pmod8$에서 모든 양의 정수 $k$에 대해 두 계수의 차이를 법 32로 구했다. $N\equiv5\pmod8$에서 법 128의 합동식은 원래 조건 $k\equiv4\pmod8$을 넘어 4의 모든 양의 배수에서 성립한다.

원 논문 식 (1.1)의 생성함수부터 최종 정리까지 Lean 커널에서 재검증했다. 오버파티션을 직접 세는 정의와 생성함수를 연결하는 증명은 논문 1절에 있다. 선행 연구 조사만으로 최초 증명 여부를 확정할 수 없다.

## Disclosure

The author requested this investigation. OpenAI Codex generated the arguments, manuscript, formal proofs and verification scripts. No independent human review is claimed.

**Model ID:** GPT-6 (exact ID unavailable)
