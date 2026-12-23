# Counting restricted overpartitions by their gaps

Maity, Saikia and Talukdar, [arXiv:2612.30124v1, p. 2](https://arxiv.org/pdf/2612.30124v1#page=2), use the **last** occurrence of each distinct part in decreasing order as its only eligible overlined occurrence. A part that is not overlined must differ from its successor by an even integer. The last part has successor zero. This includes the condition on odd smallest parts.

## The objects counted in Lean

The module `MST87.Gaps` uses pairs of a natural number and a Boolean overline flag. A restricted overpartition of weight \(n\) is encoded by a list of length \(n\) in weakly increasing order. Reverse the usual list of positive parts, retaining each flag, and prepend enough unmarked zeros. Every positive part contributes at least one, so there is always room. Deleting those zeros and reversing recovers the original overpartition. At \(n=0\) the empty list is the unique object.

Write \(a_0=0\) and let \(a_i\) be the size of the \(i\)-th entry. The predicate `Restricted n xs` requires total weight \(n\) and, at every position,

* \(a_i\ge a_{i-1}\).
* A marked entry satisfies \(a_i>a_{i-1}\).
* An unmarked entry satisfies \(a_i-a_{i-1}\equiv0\pmod 2\).

Consequently no zero is marked. The strict inequality selects precisely the first occurrence in increasing order, hence the last in decreasing order. At the first positive entry, the preceding zero implements the smallest-part rule.

## Independent choices and convolution

For a list of length \(N\), write \(g_i=a_i-a_{i-1}\). Passing between gaps and parts preserves the flags and is invertible by partial summation. The weight is

\[
\sum_{i=1}^N a_i=\sum_{i=1}^N(N+1-i)g_i.
\]

Gap zero allows only an unmarked entry. A positive odd gap forces a mark, and a positive even gap allows either flag. Thus if \(c(g)\) counts the possible flags,

\[
G(X)=\sum_{g\ge0}c(g)X^g
=\frac{1+X+X^2}{1-X^2}.
\]

The coefficient calculation in `G_clear` proves this identity after multiplication by \(1-X^2\). The factor for multiplicity \(d=N+1-i\) satisfies

\[
(1-X^d)(1-X^{2d})G(X^d)=1-X^{3d}.
\]

The finite set `U N m` contains all lists of \(N\) flagged gaps of weight \(m\). Its construction separates the first gap and partitions the possibilities according to its contribution \(a\) and the remaining weight \(b\), with \(a+b=m\). This union is disjoint because the first entry determines \(a\). The resulting cardinality recurrence is exactly the coefficient convolution for

\[
Z_N(X)=\prod_{d=1}^{N} G(X^d)
=\prod_{d=1}^{N}\frac{1-X^{3d}}{(1-X^d)(1-X^{2d})}.
\]

The lemmas `card_U` and `Z_eq` establish the recurrence and product in \(\mathbb Z[[X]]\). The lemmas `encode_decode`, `decode_encode` and `memU_iff` prove the correspondence between the lists of gaps and lists of parts, including the weight formula. Taking \(N=m=n\) gives precisely the coefficient used by `MST87.t`. Factors with \(d>n\) cannot affect degree \(n\).

The lemmas `MST87.Gaps.restricted_finite` and `MST87.Gaps.restricted_count` prove finiteness and the cardinality identity

\[
\#\{\,xs:\operatorname{Restricted}(n,xs)\,\}=t(n).
\]

## Returning to the original ordering

In the module `MST87.Original` the predicate `Original n xs` requires weight \(n\), positive parts, and the local rule `Valid 0 xs.reverse`. This reads the original list from right to left with a virtual successor zero. In particular the original list is weakly decreasing. It has no padding or prescribed length.

The functions `pack` and `unpack` implement the reversal and padding correspondence described above. The proofs `pack_ok` and `unpack_ok` show both directions preserve admissibility and are mutually inverse on their domains. Finally `MST87.Gaps.original_finite` and `MST87.Gaps.original_count` give finiteness and

\[
\#\{\,xs:\operatorname{Original}(n,xs)\,\}=t(n).
\]

This proves the generating function (1.2) used in the conjecture, coefficient by coefficient.
