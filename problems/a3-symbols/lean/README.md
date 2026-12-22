# Verifying the He–Li–Yang dimension formula

[Main theorem](A3/Main.lean) · [Lean statements](statements.txt) · [Kernel replay](replay.txt) · [Manuscript, §6](../a3.pdf)

The project proves the all-weight result in Section 2.4 of [He, Li and Yang](https://doi.org/10.1007/JHEP06(2021)119), immediately after (2.20). The corresponding passage in [arXiv v3](https://arxiv.org/pdf/2103.02796v3#page=17) follows (2.19). The original first-entry condition is the only restriction beyond integrability. Products are included.

## Statement and scope

The final statement is `A3.conjecture` in [Main.lean](A3/Main.lean). Its only hypothesis is $1\le k$.

$$
\dim_{\mathbb Q} S_k=\frac32\,4^{k-1}+2\cdot 3^{k-1}-2^{k-2}.
$$

The last exponent is an integer, so the final term is $1/2$ at weight one. The all-weight theorem uses rational arithmetic. [Series.lean](A3/Series.lean) also proves $d_0=1$ and the formal power series identity after multiplication by the denominator.

A symbol is a rational coefficient function on lists of indices from 0 through 8. Weight $k$ means it vanishes off lists of length $k$. The function vanishes on words starting with indices 3 through 8. For **each** prefix and suffix, summing over the two intervening slots gives zero against all three components of the logarithmic wedge. See `A3.mem_symbolSpace` for this precise membership statement.

The underlying field of differential coefficients is the fraction field of $\mathbb Q[u,v,w]$. The nine polynomials, in order, are

$$
u,\ v,\ w,\ 1-u,\ 1-v,\ 1-w,\ 1-uw,\ 1-vw,\ 1-u-v+uvw.
$$

The Lean proof constructs a linear equivalence with functions on normal words. The manuscript gives this argument in §6 and a separate PBW proof in §§2–5. The formal development covers the dimension conjecture and the series identity. The individual PBW lemmas, additional adjacency restrictions and the evaluation of any particular Feynman integral are outside its scope.

## Proof map

| Step | Verified result | Source |
| --- | --- | --- |
| Define the alphabet and its three partial derivatives | Polynomial numerator identities agree with the regular locus | [Polynomial](A3/Polynomial.lean) · [LogForms](A3/LogForms.lean) |
| Work over rational functions | The ordered sum of all 81 pair contributions is equivalent to the polynomial test. The logarithmic differentials are independent over the rational constants | [Rational](A3/Rational.lean) · [FieldIndependent](A3/FieldIndependent.lean) |
| Find the relations | Clearing the denominator gives 26 equations. Necessity uses exact evaluations and sufficiency uses polynomial identities | [AlphabetRows](A3/AlphabetRows.lean) · [Alphabet](A3/Alphabet.lean) |
| Change letters | The invertible transformation in every tensor slot preserves weight and carries the first-slot and wedge tests to the adapted relations | [Change](A3/Change.lean) · [Transport](A3/Transport.lean) |
| Prove uniqueness | A symbol vanishing on the accepted words vanishes everywhere | [Unique](A3/Unique.lean) |
| Construct extensions | The derivations satisfy the commutator identities. Two successive block extensions preserve the boundary conditions | [Action](A3/Action.lean) · [Upper](A3/Upper.lean) · [Propagate](A3/Propagate.lean) · [Lower](A3/Lower.lean) |
| Recover arbitrary coordinates | Tables on the accepted words extend to admissible symbols of the same weight | [Seed](A3/Seed.lean) · [Extension](A3/Extension.lean) |
| Count | The linear equivalence and recursive count give the finite dimension in all weights | [Dimension](A3/Dimension.lean) · [Core](A3/Core.lean) · [Main](A3/Main.lean) |

The adapted indices $0,\ldots,8$ correspond to $(b,r,s,e,a,p,q,c,f)$ in the notation of the manuscript. In regular expression notation the normal words in this alphabet are

~~~text
(2[12]*(0[0123]*)?)?([56][456]*)?
~~~

For instance the empty word is allowed. The three one-letter words are 2, 5 and 6. The transformed first letters refer to this adapted basis. In the original basis the allowed indices are 0, 1 and 2.

## Reproduce the verification

Install the Lean toolchain specified by `lean-toolchain` using elan. From this directory run

~~~sh
lake exe cache get
bash verify.sh
~~~

The project pins Lean and Mathlib to v4.24.0. The manifest records the exact revisions. The build uses `--trust=0` and treats warnings as errors. [Statements.lean](Statements.lean) prints the definitions and statements with their transitive axiom dependencies. [Replay.lean](Replay.lean) starts from the imported dependency modules alone, replays the local declarations through the Lean kernel and checks that the target theorems are present. It rejects local axioms, unsafe or partial declarations and any axiom outside the three standard ones. Lean and the imported dependencies are the base of this check.

[verify.txt](verify.txt) records the complete output of [verify.sh](verify.sh). No Python calculation or finite-weight table is used in the Lean proof.

The author requested this investigation. OpenAI Codex generated the derivation, Lean sources, manuscript and internal verification. Independent human peer review remains pending.
