# The 7-step by a septic dissection and a quartic relation

This reduction uses Euler's and Jacobi's expansions and elementary lattice bijections.
Together with reduction.md it proves [Maity–Saikia–Talukdar Conjecture 8.7](https://arxiv.org/pdf/2612.30124v1#page=22)
without a modular-form coefficient bound. The two final checks below are
identities of finite polynomials, independent of the number of coefficients
of the infinite products. This note explains the argument on paper.
The Lean statements and their precise scopes are in the source files.

## 1. Goal and notation

Let
\[
 e(q)=q\prod_{j\ge1}(1-q^{24j}),\quad A=e(q),\quad B=e(q^3),
 \quad C=e(q^{49}),\quad D=e(q^{147}).
\]
The previous reduction gives
\[
 \sum_{n\ge0}t(72n+69)q^n\equiv128 f_1^{14} f_3^3\pmod{512}.
\]
As \(A^{14}B^3=q^{23} f_1(q^{24})^{14} f_3(q^{24})^3\),
it suffices to prove that
\[
 [q^{7m}] A^{14} B^3\equiv 0\pmod4
 \quad\text{if }m\bmod7\in\{1,2,4\}.
\]
Indeed \(m\) here equals \(168n+65,168n+113,168n+137\) for
the three progressions, respectively. Write \(\Pi_j\) for the
projection retaining exactly exponents congruent to \(j\bmod7\),
without dividing exponents by 7. All Laurent series below have only
finitely many negative exponents. Congruences of rational expressions
can be read in the localization of integer Laurent series at the
series with nonzero reduction modulo 2. Equivalently reduce first
modulo 4 and use the Laurent series ring there. An element with
nonzero reduction modulo 2 is invertible in that ring.

Euler's pentagonal number theorem and Jacobi's identity give
\[
 e(q)=\sum_{n\in\mathbb Z}(-1)^n q^{(6n-1)^2},
 \quad e(q)^3=\sum_{n\ge0}(-1)^n(2n+1)q^{3(2n+1)^2}.
\]
Consequently \(A^3\) has support in classes \(0,3,5,6\) and
\(B^3\) in classes \(0,1,2,4\) modulo 7.

## 2. The normalized 7-dissection

Write \(Q=q^{168}\), \(p=Q^7\), and
\[
 e_{a,b}(n)=a n(n-1)/2+b n,
 \qquad H_{a,b}=\sum_{n\in\mathbb Z}(-1)^n Q^{e_{a,b}(n)},
 \qquad E_j=H_{7,j}.
\]
In particular \(E_{7-j}=E_j\) under the index change \(n\mapsto -n\).
The specialized quintuple identity in Appendix A gives
\[
 \widehat A=-A/C=1+a+d+b,
 \quad a=-q^{-48} E_2/E_1,\quad
 d=-q^{72} E_1/E_3,\quad b=q^{-24} E_3/E_2 .
\]
For clarity, the two respective indices of the pentagonal sum are
\(7n+j-1\) and \(-7n-j-1\) for \(j=1,2,3\), producing the
components \(a,b,d\) in that order after normalization. The indices
\(7n-1\) give \(-C\) before normalization. Thus \(a,d,b\) have
exponent residues \(1,2,4\). Their product is exactly 1.

Put \(k=a^2/d\). The coefficient class 1 of
\(\widehat A^3\) is zero. Expanding it and dividing by 3 over
the integers yields \(a+b^2+d^2 b=0\). Using \(adb=1\), we get
\[
 U:=a^7=-\frac{k^3}{1+k},\qquad
 \widehat A=1+a+\frac{a^2}{k}-\frac{(1+k)a^4}{k^2}.
\]
In particular \(k=-Q^{-1}E_2^2 E_3/E_1^3\).

Write \(\widehat B=-B/D=1+\alpha+\delta+\beta\) where the new
components are those of \(\widehat A\) with \(q\) replaced by \(q^3\).
Set \(x=a^3/\alpha\). Thus
\[
  x=\frac{E_2^3 E_1'}{E_1^3 E_2'},\qquad E_j'=E_j(Q^3)
\]
so \(E_j'=H_{21,3j}\). The mixed identity
\[
 E_1 E_3' - E_3 E_2' + Q E_2 E_1'=0
\]
follows from the binary lattice bijections in Appendix B. Dividing by
\(E_1 E_3'\) gives \(1+ab\alpha\delta+a\delta=0\).
Indeed the two terms following 1 are respectively
\(-E_3 E_2'/(E_1 E_3')\) and \(Q E_2 E_1'/(E_1 E_3')\).
Since \(b\alpha=k/x\), this gives \((k+x)a\delta=-x\). The equation
\(\alpha\delta\beta=1\) then shows \(a^2\beta=-(k+x)\). Thus
\[
 \widehat B=1+\frac{a^3}{x}-\frac{k+x}{a^2}
                -\frac{x}{a(k+x)},\qquad
 t:=k(q^3)=\frac{k^3(k+x)}{(1+k)x^3}.
\]
Here and below this local symbol \(t\) represents a parameter,
independent of the original partition function.

## 3. A single quartic relation

For polynomials in a symbol \(a\) reduce exponents by \(a^7=U\).
Denote by \(X_i,Y_i,Z_i\) the coefficients of \(a^i\)
in \(\widehat A^3,\widehat B^3,\widehat A^{14}\), respectively,
in this reduced form. Rational functions in \(k,x\) have only
exponents divisible by 7, so these reductions perform genuine
congruence-class projections after substitution.
The coefficient \(Y_3\) vanishes because of the support of \(B^3\).
Direct expansion gives
\[
 Y_3=\frac{-3F}{k^3 x(k+x)},\qquad
 F=k^4 x-k^4+3k^3 x^2+3k^2 x^3+3k^2x^2
       +kx^4+2kx^3+x^4-x^3.
\]
Thus \(F=0\) identically. The leading coefficient of this
polynomial in \(x\) is \(1+k\).

## 4. Two elementary auxiliary identities modulo 2

First,
\[
 A^3 B^3\equiv A^{12}+B^{12}\pmod2.
\]
Indeed the left side counts positive odd pairs \(u,v\) of exponent
\(3(u^2+3v^2)\). Choose the sign of \(v\) making \(u\equiv v\pmod4\).
Put \(h=(u+3v)/4\), \(j=(u-v)/4\). These have opposite parity
and give \(u^2+3v^2=4(h^2+3j^2)\). Conversely the pairs of opposite
parity modulo simultaneous negation give exactly the original positive
pairs by \(u=|h+3j|,v=|h-j|\). Those with both entries nonzero
occur in pairs when one sign is changed. Only the two axes survive
modulo 2 and yield the right side by Frobenius and Jacobi's identity.

Next,
\[
 \Pi_0(A^{14})\equiv C^{14}+e(q^7)^2\pmod2.
\]
Write \(A^{14}=A^2(A^3)^4\). Euler's and Jacobi's series show
that modulo 2 its exponents are \(2(u^2+6v^2)\), once per
positive odd pair with \(3\nmid u\). Divisibility by 7 is equivalent
to \(u\equiv\pm v\pmod7\). Counting both sign choices counts the
pairs with \(7\mid u,v\) twice. Add these pairs once more
modulo 2, giving the term \(C^{14}\).
The double-sign sum is the number of signed solutions of
\(u\equiv v\pmod7\) modulo simultaneous negation. The substitution
\[
 h=(u+6v)/7,\quad j=(v-u)/7,\qquad
 u=h-6j,\quad v=h+j
\]
changes \(u^2+6v^2\) to \(7(h^2+6j^2)\).
Here \(h\) is odd, \(3\nmid h\), and \(j\) is even. Normalize
\(h>0\) and pair \(j\) with \(-j\). The surviving terms \(j=0\)
give \(e(q^7)^2\).

## 5. Rational parameters modulo 2

Let
\[
 R(u)=u-\frac{1}{1+u}-\frac{1+u}{u},\qquad
 S(u)=R(u)^2+R(u)+1.
\]
Expansion of the seven components gives the polynomial identity
\[
 Z_0\equiv 1+S(k)^2\pmod2.
\]
The second result of step 4 now gives
\[
 S(k)\equiv e(q^7)/C^7,\qquad S(t)\equiv e(q^{21})/D^7
 \pmod2,
\]
by injectivity of squaring over the Laurent series field of
characteristic 2 and by replacing \(q\) by \(q^3\).

Define
\[
 r=\frac{X_3+U X_6 Y_4}{U^3 X_6^4},\qquad s=1-r .
\]
We have \(r\equiv C^9/D^3\) and \(s\equiv D^9/C^3\) modulo 2.
Indeed the first identity of step 4 gives
\[
 \widehat A^3 \widehat B^3\equiv
 (C^9/D^3)\widehat A^{12}+(D^9/C^3)\widehat B^{12}.
\]
In residue 3 the left side gives \((X_3+UX_6Y_4)a^3\) because
\(Y_0=7\). The right side gives \((C^9/D^3)U^3 X_6^4 a^3\)
by Frobenius and the stated supports. Furthermore
\(X_6=-(3k^2+9k+5)/k^3\) has nonzero reduction. The assertion
for \(s\) follows by using step 4 at \(q^{49}\).
All these denominators are nonzero modulo 2. For the rational
parameters this also follows from \(k=-Q^{-1}+O(1)\),
\(x=1+O(Q)\) and the identities just proved.

## 6. Finite algebraic certificate and support

Let \(P\) be the reduced constant component of
\(\widehat A^{14}\widehat B^3\). The following identity holds
modulo 4 and the quartic \(F\):
\[
 P+1\equiv 2\bigl(S(k)^3 r(1+rs)+S(t)s/r+S(k)^6 r^5s+1/r\bigr).
\]
For precision, a reproducible polynomial certificate for this
identity and the expansion of \(Z_0\) in step 5 is in
**sevencheck.py**. It uses exact integer arithmetic with
python-flint 0.9.0. The reduction can be described as follows.

1. Use arrays indexed from 0 through 6. Multiply terms with
indices \(i,j\) into slot \((i+j)\bmod 7\), with one factor
\(U\) if \(i+j\ge7\).
2. Form the rational expressions displayed above, canceling
common factors. The numerator of the last congruence after
subtraction has bidegree \((112,48)\) in \(k,x\).
3. Reduce coefficients modulo 4. For each current highest degree
\(j\ge4\) of \(x\) replace the polynomial \(G\) by
\((1+k)G-[x^j]G\,x^{j-4}F\), reducing coefficients modulo 4.
The final remainder is zero. This suffices because \(1+k\)
is invertible after evaluation. The calculation in step 5 only
uses coefficient reduction modulo 2.

Finally \(P=-\Pi_0(A^{14}B^3)/(C^{14}D^3)\) by normalization.
Set \(G=e(q^7)\) and \(H=e(q^{21})\). Substituting the formulas
from step 5 and multiplying by \(C^{14}D^3\) yields
\[
\begin{aligned}
  \Pi_0(A^{14}B^3)\equiv{}& C^{14}D^3+
  2\big((C^2+C^8D^6)G^3+C^2D^8H\\
  &\qquad +(C^5+C^2D^9)G^6+C^5D^6\big)\pmod4.
\end{aligned}
\]
For the third summand inside the parentheses, the simplification
uses \(rs=C^6 D^6\) and \(C^5 r=C^5+C^2D^9\) modulo 2. All signs
attached to multiples of 2 are immaterial modulo 4. This expression
is polynomial, so the conclusion also holds in the original power
series ring. Indeed multiplying by any series nonzero modulo 2 is
injective modulo 4, by cancelling twice in the power series ring
over the field with two elements.

The powers of \(C,D\) are supported on multiples of 49. By the two
series identities from step 1 and Frobenius, the exponents of
\(G^3,H,G^6\) divided by 7 are respectively congruent to \(3u^2\),
\(3u^2\) and \(6u^2\) modulo 7 whenever their coefficients are odd.
Each is zero or a quadratic nonresidue. No term can contribute to
the nonzero square classes \(1,2,4\) after division of exponents by 7.
This proves the assertion of step 1 and completes the reduction.

## Appendix A. A direct lattice proof of the 7-dissection

Fix \(j\in\{1,2,3\}\). Let \(W(h)=\sum_{i\in\mathbb Z}(-1)^i q^{h(i)}\) for
each of the following quadratic functions.
\[
 L(i)=(42i+6j-7)^2,\qquad R(i)=(42i+6j+7)^2,\qquad
 T(i)=(6j-7)^2+1176 e_{3,1}(i).
\]
The precise identity used in the proof is
\[
 (W(L)+W(R))E_j=W(T)E_{2j}.
\]
In the three products use pairs \((i,h)\in\mathbb Z^2\). Their
exponents are \(L(i)+168e_{7,j}(h)\), \(R(i)+168e_{7,j}(h)\)
and \(T(i)+168e_{7,2j}(h)\) respectively, each with sign
\((-1)^{i+h}\). Pair the terms as follows. Parity refers to the sum
of the coordinates. The table gives the forward coordinates
\((u,v)\) and the inverse coordinates \((i,h)\).

| source and target | forward | inverse |
|---|---|---|
| L even to T even | \(((h-i)/2,(3i+h)/2)\) | \(((v-u)/2,(v+3u)/2)\) |
| R odd to T odd | \(((i-h+1)/2,(3i+h+1)/2)\) | \(((v+u-1)/2,(v-3u+1)/2)\) |
| L odd to R even | \(((i+h-1)/2,(3i-h+1)/2)\) | \(((u+v)/2,(3u-v+2)/2)\) |

The maps are integral on the indicated classes, and substitution
shows that corresponding exponents agree. The last row cancels
two summands on the left, while the first two rows account for
all terms on the right. All sums at a fixed exponent are finite.
This is the identity formalized by `MST87.Seven.Quint.W_product`.

The two Euler indices from step 2 give
\(-\Pi_{j^2\bmod7}(A)=(-1)^j(W(L)+W(R))\).
Euler's formula also gives
\(W(T)=q^{(6j-7)^2}(p;p)_\infty=q^{(6j-7)^2-49}C\).
Thus the quotient by \(C\) of the negative component is
\((-1)^j q^{36j^2-84j} E_{2j}/E_j\), giving exactly the three
expressions in step 2.

### Jacobi and Euler specializations

To see both basic expansions from the formal Jacobi triple product, write
\[
 H(z;p)=\sum_{n\in\mathbb Z}(-1)^n p^{n(n-1)/2}z^n
       =(p;p)_\infty(z;p)_\infty(p/z;p)_\infty.
\]
Euler's pentagonal expansion follows immediately from
\(H(q;q^3)=(q;q)_\infty\). Jacobi's cubic expansion follows
by differentiating \(H(z;p)\) in \(z\) at 1, giving
\(-(p;p)_\infty^3\) on the product side and pairing indices
\(-n\) and \(n+1\) on the sum side. This differentiation is
formal in each Laurent polynomial. Alternatively one can divide
each paired summand by \(1-z\) before setting \(z=1\).

## Appendix B. The binary mixed identity

In the notation of step 2, the required identity is
\[
 H_{7,1}H_{21,9}-H_{7,3}H_{21,6}+QH_{7,2}H_{21,3}=0.
\]
The Lean declaration `MST87.Mixed.relation` proves exactly this series
identity with \(H_{a,b}\) defined by its sum. To verify it directly
index the three products by
integer pairs as follows. The signs in the last column include the
prefactor in the identity.

| class | exponent | sign |
|---|---|---|
| A | \(e_{7,1}(i)+e_{21,9}(j)\) | \((-1)^{i+j}\) |
| B | \(e_{7,3}(u)+e_{21,6}(v)\) | \(-(-1)^{u+v}\) |
| C | \(1+e_{7,2}(s)+e_{21,3}(t)\) | \((-1)^{s+t}\) |

Pair the positive terms with the negative ones in the following order.

| source and target | forward map | inverse |
|---|---|---|
| A even to B even | \((u,v)=((i-3j)/2,(i+j)/2)\) | \((i,j)=((u+3v)/2,(v-u)/2)\) |
| B odd to C odd | \((s,t)=((u-3v+1)/2,(1-u-v)/2)\) | \((u,v)=((1+s-3t)/2,(1-s-t)/2)\) |
| C even to A odd | \((i,j)=((2-s-3t)/2,(t-s)/2)\) | \((s,t)=((1-i-3j)/2,(1-i+j)/2)\) |

Parity refers to the sum of the two indices. Each displayed map
has integral coordinates in the given class, lands in the stated
target, and preserves exponents by substitution. The inverse maps
give bijections. This cancels every term, proving the identity.
The same transformations are rotations in the norm
\(x^2+3y^2\), with residue representatives
\((14i-5,14j-1)\), \((14u-1,14v-3)\), and
\((14s-3,-14t+5)\).

## Appendix C. Connection to the Lean certificate

The formal proof clears all denominators before evaluating a congruence.
The tables in `MST87.Septic.Certificate` represent
\[
 P=p_N/p_D,\qquad S(k)=a_N/a_D,\qquad S(t)=b_N/b_D,
 \qquad r=r_N/r_D .
\]
The first pair is used modulo 4. The last three need only be valid
modulo 2 because their contributions are multiplied by 2. The formal
proof derives those last three ratios from the paired identities of
step 4, including their scaled versions. In particular, the projection
of \(A^{12}\) in residue 3 has an odd coefficient at exponent 108,
so it can be cancelled after localization. Each denominator, as well
as \(r_N\), is a unit there. One direct test is that
\(k^{-1}=-Q E_1^3/(E_2^2 E_3)\) has constant term 0 and \(x\) has
constant term 1. After multiplication by \(k^{-d}\), where \(d\)
is the highest \(k\)-degree of a table, its constant term is its
leading coefficient evaluated at \(x=1\). The five values for
\(p_D,r_D,a_D,b_D,r_N\) are all 1 with the chosen representatives.
The Lean declaration `MST87.Seven.denom_units` checks these five
facts using reversed Horner evaluation.

For the identity of step 6 let \(G\) be the cleared polynomial
obtained with the multiplier \(p_D a_D^6 b_D r_D^6 r_N\), using
\(s=1+r\) in the part multiplied by 2. The proof verifies an
explicit polynomial \(J\) such that \(G+JF\) has every coefficient
divisible by 4. Since the coefficients are represented by nonnegative
integers, evaluation at \((k,x)=(M,M^{160})\) with \(M=2^{64}\)
encodes all coefficients as separate base-\(M\) digits, once the
bounds on total coefficient mass and row lengths are proved.
The code checks those bounds and checks that the two low bits
of every digit are zero. The theorem `MST87.Septic.Certificate.reduction`
then applies to every commutative ring of characteristic dividing 4.
The computation in `sevencheck.py` is a separate way of checking
the rational identity on paper and is not used by the Lean code.
