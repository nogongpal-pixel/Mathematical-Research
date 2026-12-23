# A positive expansion for the Andrews–Chan–Kim–Osburn overpartition series

[한국어 해설](README.ko.md) · [Paper](proof.pdf) · [LaTeX](proof.tex) · [arXiv source ZIP](acko-arxiv.zip) · [Full ZIP](acko-4-5.zip) · [Kernel record](verification.txt)

**Manuscript K · December 23, 2026**

For the two generating series defining $A_k(n)$ and $B_k(n)$ on [page 11 of Andrews, Chan, Kim and Osburn](https://arxiv.org/pdf/1309.0381v2#page=11), we prove [inequality (4.5)](https://arxiv.org/pdf/1309.0381v2#page=13) with an exact threshold. For all $k\ge1$ and $n\ge0$,

- if $n<2k-1$, then $A_k(n)=B_k(n)=0$,
- if $n\ge 2k-1$, then $A_k(n)>B_k(n)$.

[Kim, Kim and Seo, Theorem 1.1](https://arxiv.org/pdf/1309.3669v4#page=3) proves strict inequality for fixed $k$ and sufficiently large $n$.

## Proof

Write $h=2k-1$. Theorem 1.2 expresses the difference as a sum indexed by $s\ge0$. For $d=h+2s$, its summand is

$$
\frac{q^{h+3s}(1-q^h)}{(1-q^d)\prod_{i=1}^{d}(1-q^i)}
\begin{bmatrix}d\\s\end{bmatrix}_{q^2}.
$$

After cancellation every coefficient is nonnegative. The first term alone is $q^h/\prod_{i=1}^h(1-q^i)$, so all degrees from $h$ onward occur. The formalization derives the expansion by telescoping finite sums and comparing stabilized coefficients. The proof has no cutoff on $k$ or $n$ and takes no external series identity as a hypothesis.

| Lean file | What is checked |
| --- | --- |
| [Base](lean/ACKO/Base.lean) and [Bridge](lean/ACKO/Bridge.lean) | Product coefficients, odd and even lengths, and partial theta recurrences |
| [Step](lean/ACKO/Step.lean) and [Stable](lean/ACKO/Stable.lean) | The two finite telescoping identities and passage to formal series |
| [Limit](lean/ACKO/Limit.lean) and [Theta](lean/ACKO/Theta.lean) | Evaluation of the constant series and identification of the difference |
| [Positive](lean/ACKO/Positive.lean) | Gaussian recurrence, cancellation and positivity |
| [ACKO](lean/ACKO.lean) | `positive_expansion`, `acko_4_5`, `strict_iff` and `equality_iff` |

## Scope of the string interpretation

The two defining sums retain **both** binomial factors at a repeated forbidden size. In the alternative reading in Section 5, an exclusion on the remaining unmarked parts is applied only once per size. At $k=1$ and length four the two sizes are both 10. At $n=45$ the defining series give a difference of $29{,}589$ and the alternative reading gives $-5$. See the [direct enumeration](check_strings.py) and [output](strings.txt). The latter computation is separate from the Lean proof.

## Reproduce

Run from this directory or the root of the extracted full ZIP with Bash 4+, Git and elan installed. The first command obtains cached dependencies for the pinned Mathlib release. In the ZIP, `sha256sum -c SHA256SUMS.txt` verifies the contents.

```sh
(cd lean && lake exe cache get)
bash lean/check.sh
python3 -B check_strings.py
```

The [audit](lean/Audit.lean) prints the statements, definitions and axiom lists. The [checker](lean/Replay.lean) starts with an empty environment at trust level zero. It replays 5,977 declarations for [12 targets](lean/targets.txt) with Lean 4.24.0 and Mathlib v4.24.0. It verifies the target types and proof terms and permits only `propext`, `Classical.choice` and `Quot.sound`. The [record](verification.txt) includes the build, axiom audit and replay output. The two KS helper files are shared with manuscript J.

The source-only ZIP contains one self-contained file, `proof.tex`. Run pdfLaTeX three times on it. No external bibliography or figures are needed.

The author requested this investigation. OpenAI Codex developed the arguments and wrote the paper, Lean proofs and checks using the repository's existing verification infrastructure. The manuscript is a research draft. Kernel verification does not establish priority or independent peer review.
