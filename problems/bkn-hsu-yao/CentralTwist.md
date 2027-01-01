# Incompatible boundary exponents for the central twist in Hsu–Yao 1.6

**Model ID:** GPT-6 (exact ID unavailable)

## Scope

The reference throughout is Chun-Hsien Hsu and HaoYun Yao, [*Schwartz spaces on L-monoids: non-Archimedean*, arXiv:2607.28507v2](https://arxiv.org/pdf/2607.28507v2). The source PDF has SHA-256 `fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17`.

Conjecture 1.6 (p. 4), repeated as Conjecture 7.4 (p. 57), asks for inclusion of the compactly supported locally constant functions on the monoid, restricted to the group, in the spectral Schwartz space up to a unique central twist. We use the definition in §4.3, pp. 26–27, with actual local factors on the split minimal torus. The argument tests the existence part for a single smooth quasi-character multiplying all functions. Allowing the inverse character gives the same question.

**Claim.** For the data below there is one function $f\in C_c^\infty(X_\rho(F))$ such that for every smooth character $\theta:G(F)\to\mathbb C^\times$, the function $\theta f|_{G(F)}$ fails the necessary condition (S2) already for the minimal Levi. In particular this rules out every twist by a complex power of $|\nu|$.

The representation $\rho$ is **reducible**. This matters because the initial hypotheses on pp. 1 and 13 allow such representations. The discussion after Conjecture 7.4 singles out the irreducible case for a proposed formula for the shift. That narrower case and the locality question in Conjecture 1.5 are outside this conclusion.

## The group and the cone

Let $F=\mathbb Q_5$, $\mathcal O=\mathbb Z_5$, $\varpi=5$, $q=5$, $v(\varpi)=1$, $|\varpi|=q^{-1}$. Take
$$
G=\mathbb G_m\times\mathrm{SL}_2\times\mathrm{SL}_2,
\qquad \nu(z,A,B)=z.
$$
On the dual group $\mathbb C^\times\times\mathrm{PGL}_2(\mathbb C)^2$ set
$$
\rho(u,g,h)=u\left(\mathrm{Sym}^2(g)\oplus\mathrm{Sym}^4(h)\right).
$$
The even symmetric powers are those of the standard representation of the double cover $\mathrm{SL}_2$, descending through its central kernel. Extend trivially on the Weil group. Thus $\rho$ is tempered in the sense of §2.9 and $\rho\circ\nu^\vee(u)=uI_8$ as required in (G).

Write $D(t)=\operatorname{diag}(t,t^{-1})$. Use $T$ with coordinates $(z,D(t),D(s))$ and the upper triangular Borel $P=TN$. In the resulting cocharacter lattice the weight multiset is
$$
W=\{(1,i,0):-1\le i\le1\}\ \sqcup\ \{(1,0,j):-2\le j\le2\},
$$
with integer indices. Indeed the primitive character of each dual adjoint torus pulls back to the square of the diagonal coordinate of the double cover. In particular $(1,0,0)$ occurs twice. The convex hull at first coordinate one is the diamond with vertices $(\pm1,0),(0,\pm2)$. Its cone and dual cone are
$$
C=\{(d,m,n):2|m|+|n|\le 2d\},
\qquad C^\vee=\{(r,s,t):r\ge\max(|s|,2|t|)\}.
$$

## A compact open test set on the actual monoid

Use §7, (7.0.1), p. 56. The dominant weights
$$
(1,0,0),\ (1,1,0),\ (2,0,1),\ (2,1,1),\ (2,2,1)
$$
and their Weyl translates generate even the integral semigroup in $C^\vee$. After sign changes assume $s,t\ge0$. Allocate $\min(s,2t)$ units of $s$ among $t$ triples $(2,*,1)$ with middle entries from $0$ to $2$, then allocate the rest among $r-2t$ triples $(1,*,0)$ with middle entries $0$ or $1$. Thus the construction identifies $X_\rho$ with the normalization of the closure of the map
$$
(z,A,B)\longmapsto
\big(z,\ zA,\ z^2B,\ z^2(A\otimes B),\ z^2(\mathrm{Sym}^2 A\otimes B)\big).
$$
These representations are defined over $F$. The locus $z\ne0$ recovers the original group by division in the first three coordinates. Normalization is finite for an affine variety over a field, and in characteristic zero it commutes with separable extension here. Equivalently the split construction over $F$ gives the stated model by descent from (7.0.1).

Take $f$ to be the indicator of the inverse image of entrywise integral matrices in these coordinates, using the standard monomial basis for the symmetric square. This set is clopen by continuity and compact by finiteness. Explicitly, choose finitely many extra affine coordinates integral over the coordinate ring of the closure. Each satisfies a monic equation with bounded coefficients on the integral base set. Its roots are bounded by the ultrametric inequality, so the inverse image is closed in a compact box.

Write $d=v(z)$ and let $q^i=\|A\|_{\max}$ and $q^j=\|B\|_{\max}$ be maximum entry norms. Determinant one implies $i,j\ge0$. Every entry of $A$ has its square among the entries of $\mathrm{Sym}^2 A$, and all entries there are integral quadratic polynomials. Consequently $\|\mathrm{Sym}^2 A\|_{\max}=q^{2i}$. Maximum norms multiply under tensor products. Integrality of the last block is equivalent to $2i+j\le2d$, which implies the remaining conditions. Hence on the group
$$
f(z,A,B)=\mathbf 1_{2i+j\le 2d}.
$$
This is bi-invariant under $K=\mathcal O^\times\times\mathrm{SL}_2(\mathcal O)^2$, since both integral matrices in the two compact factors and their inverses have norm at most one.

## The minimal Levi test

Every smooth character of $G(F)$ factors through $z$. Indeed each $\mathrm{SL}_2(F)$ is generated by its upper and lower elementary unipotents, each of which is a commutator by conjugating with $D(2)$ and using $2^{\pm2}-1\ne0$. Write
$$
\theta(z)=a^{v(z)}\omega(z),\qquad a=\theta(\varpi)\ne0,\qquad \omega(\varpi)=1 .
$$
The character $\omega$ is unitary by compactness of the units. Take $\sigma=\omega^{-1}\boxtimes1\boxtimes1$ on $T(F)$, a unitary discrete series modulo the center of the torus. Use variable unramified characters
$$
\chi(z,D(t),D(s))=X^{v(z)}Y^{v(t)}Z^{v(s)}.
$$
For $\operatorname{Ind}_P^G(\sigma\chi)$ take compact-picture vectors $v_0(k)=\omega(z_k)^{-1}$ and $w_0(k)=\omega(z_k)$ in the representation and its smooth dual. These have the required $K_P$ covariance in §2.4, p. 8. Their matrix coefficient is $\omega(z)^{-1}$ times the normalized unramified spherical coefficient, by the pairing there. Thus $\omega$ cancels against the twist in the integral.

Let $I(X,Y,Z)$ denote the resulting zeta integral in (S2) for $\theta f$. With the Haar normalizations of §2.3 and $U(x)=\left(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\right)$, its expansion is
$$
I=\sum_{d\ge0}\ \sum_{m,n\in\mathbb Z}
 a^d q^{m+n} X^dY^mZ^n
 \int_{F^2} f\big(\varpi^d,U(x)D(\varpi^m),U(y)D(\varpi^n)\big)\,dx\,dy .
$$
To see the constant, first work on a fixed $d$-shell, compact in $G(F)$ on the support. The left $K$-average defining the spherical coefficient disappears by left invariance of $f$. For $g=u t k$ in Iwasawa order, Haar integration contributes $\delta_P(t)^{-1}\,du\,dt\,dk$ and the normalized spherical vector contributes $\delta_P(t)^{1/2}\chi(t)$. Their product yields $q^{m+n}\chi(t)$ because $\delta_P(t)=q^{-2m-2n}$. Torus units on the right are absorbed into $K$ and have volume one. The formula also follows by changing variables from the $t u k$ order in §2.3.

We have $i\ge|m|$, $j\ge|n|$ from the diagonal entries. Hence the support lies in $C$. The off-diagonal entries give $|x|\le q^{2d}$ and $|y|\le q^{4d}$, using $i\le d$, $j\le2d$. Thus the series converges absolutely for $|X|$ sufficiently small uniformly on compact annuli in $Y,Z$. The same bounds after replacing characters by their moduli justify absolute integration of the compact average. This includes a neighborhood of sufficiently large positive $|\nu|$-exponents, as required for comparison with (S2) and Definition 2.6.

Two rays have particularly simple coefficients. At $(d,m,n)=(k,k,0)$ or $(k,0,2k)$ with $k\ge0$, both $m,n$ are nonnegative and $2m+n=2d$. Then $i=m$ and $j=n$ are necessary and sufficient. The off-diagonal entries $x\varpi^{-m},y\varpi^{-n}$ show that the integration domain is exactly $\mathcal O^2$. In particular
$$
[X^kY^kZ^0]I=(aq)^k,
\qquad [X^kY^0Z^{2k}]I=(aq^2)^k .
$$

## The obstruction

Condition (S2) requires $I/L(0,\sigma\chi,\rho|_{{}^LT})$ to be a Laurent polynomial in $X,Y,Z$. Only split-torus local factors enter, as in §2.9 (LLC1), §2.10 (2.10.6) and §6.2 Lemma 6.4 for trivial Weil action. If $\omega$ is ramified, all eight weight characters are ramified since the first coordinate is always one. The local factor is then $1$. The first infinite ray of nonzero coefficients already contradicts (S2).

Otherwise $\omega=1$ and
$$
L(0,\sigma\chi,\rho|_{{}^LT})^{-1}
=\prod_{(1,i,j)\in W}(1-XY^i Z^j)=P(X,Y,Z).
$$
The linear functional $d-m$ is nonnegative on $C$, vanishing there only on the ray generated by $(1,1,0)$. Likewise $2d-n$ selects $(1,0,2)$. In the product $PI$, any term contributing to a selected ray has every contributing exponent on that ray, since the nonnegative values of the functional must sum to zero. The relevant weight occurs exactly once in each case. For every $k\ge1$ the two coefficients of $PI$ are therefore
$$
(aq)^{k-1}(aq-1),
\qquad (aq^2)^{k-1}(aq^2-1).
$$
A Laurent polynomial has finite support. Comparison is legitimate by uniqueness of Laurent series in the convergence region above, or by first comparing powers of $X$ and then finite Laurent polynomials in $Y,Z$. Both sequences would have to vanish eventually. Since $a\ne0$, this requires $aq=aq^2=1$, impossible for $q=5$.

This contradicts (S2) for every twist. The calculation uses the minimal torus component alone and is independent of any choices of local parameters for the nonsplit or nonabelian cases. It gives a mathematical counterexample to the general inclusion with reducible $\rho$ under the specified spectral definition. The proof above is a written argument. Any machine-checked components have their own scope.

## Exact array used in the replay

The coefficient calculation can be made uniform even for negative diagonal exponents. For $m\in\mathbb Z$ write $M=|m|$ and substitute $x=\varpi^{m-M}x'$ in the first unipotent integral. Then
$$
 \|U(x)D(\varpi^m)\|_{\max}=q^M\max(1,|x'|),\qquad q^m\,dx=q^M\,dx'.
$$
Use $N=|n|$ and the same substitution in the second integral. Group each variable by its pole order truncated at zero, using the whole unit ball at order zero. Its mass is $w_0=1$ and $w_r=q^r-q^{r-1}$ for $r>0$. Thus
$$
 [X^dY^mZ^n]I
 =a^d q^{M+N}
 \sum_{x=0}^{d}\sum_{y=0}^{2d}
 w_x w_y\,1_{\{2(M+x)+(N+y)\le 2d\}}.
$$
The indicated upper bounds lose no terms. In particular this formula only uses nonnegative powers of $q$.

The array in [Count.lean](lean/Count.lean) uses indices $(d,k,l)=(d,d-m,2d-n)$, all nonnegative on the support. Exponents outside the reindexed orthant contribute zero, and every monomial of the Euler polynomial preserves the orthant. The two absolute values are distances from $k$ to $d$ and $l$ to $2d$. The operations in the file are instantiated on paper by complex addition and subtraction, $q(x)=5x$ and $a(x)=\theta(5)x$. In particular they commute as required by the separate hypothesis and satisfy both structures, including injectivity and $q(1)\ne1$. The theorem `BKN.Scalars.twoRays` proves for this explicit double sum that neither it nor its product with the eight Euler factors has bounded $d$-degree. It has no hypotheses about the values on either ray. This first replay uses no axioms. The second replay below uses complex numbers and additive Haar integrals directly, so it does not require an identification with the interior shell counts.

## From (S2) to the machine-checked test

[Witness.lean](adic/Witness.lean) works with one compact open $U$ in the ambient space of matrix entries. Here is the exact comparison with the preceding proof.

* [Box.lean](adic/Box.lean) uses the tensor square in the last block. Over $\mathbb Q_5$, $A\otimes A$ on a two-dimensional space is the direct sum of $\mathrm{Sym}^2 A$ and $\det A=1$ in a suitable basis. Thus the span of the last two relevant blocks $z^2B$ and $z^2(A\otimes A\otimes B)$ gives the same coordinate algebra as $z^2B$ and $z^2(\mathrm{Sym}^2 A\otimes B)$. The coordinate changes use only $1/2$ and integral entries, so the integral lattices agree as well. Alternatively both max-norm criteria follow directly from the entries attaining $q^i$ and $q^j$. The proof of compactness on the normalized monoid still uses finiteness of normalization.
* In [Integral.lean](adic/Integral.lean), the integral at positive or zero degree is over $F^2$ with additive Haar measure giving $\mathcal O^2$ mass one. It integrates the character on the actual group element times the ambient indicator. The compact-picture cancellation of the central units is used before this point. In [Characters.lean](adic/Characters.lean), the cancellation identity holds for all group characters. For the induced test in the paper one only uses smooth characters. The first coordinate excludes negative degrees. In [Witness.lean](adic/Witness.lean), the inner sum ranges over all of $\mathbb Z^2$. Its reduction to a finite rectangle uses the support bound, including the shifts by negative torus exponents.
* The predicate `Passes` uses the same finite Laurent polynomial at every $Y,Z\ne0$, with equality for sufficiently small $X\ne0$ depending on $Y,Z$. To justify this from (S2) one need not assume that the original cone of convergence contains every translated ray. For any fixed $Y,Z$, choose $R>1$ such that both belong to $R^{-1}<|w|<R$. The expansion above is normally convergent on the product of these two annuli with $0<|X|<\epsilon_R$, for a sufficiently small $\epsilon_R$. Indeed at degree $d$ one has at most $(2d+1)(4d+1)$ terms, $q^{m+n}\le q^{3d}$, unipotent volume at most $q^{6d}$, and $|Y^mZ^n|\le R^{3d}$. This connected domain meets the open region of (S2) close to $Y=Z=1$ by Definition 2.6 (C2). After multiplication by the inverse factor, agreement with a Laurent polynomial there implies agreement throughout by holomorphic uniqueness. This comparison concerns a necessary implication. The Lean negation of `Passes` does not assume a power series has a value when it diverges.
* The substitutions in [Torus.lean](adic/Torus.lean) are $X=uvw^2$, $Y=v^{-1}$ and $Z=w^{-1}$. The integer map $(d,m,n)\mapsto(d,d-m,2d-n)$ is an involution. Negative Laurent exponents on the polynomial side are cleared by a uniform degree shift. Coefficient uniqueness follows by dominated convergence at the origin and induction, applied successively in the three coordinates. Every Euler factor acts on convergent sums by a shift proved in [Expansion.lean](adic/Expansion.lean).

The formal result `BKN.Five.witness` proves that one ambient compact open fails this explicit test for **every** group character. The definition of the full HY spectral space and the algebraic normalization functor lie outside this intermediate statement.

## From the explicit group integral to the two rays

The [article](paper/main.tex), §§3 and 8, and [GroupTest.lean](adic/GroupTest.lean) refine the preceding comparison. The checked predicate `ZetaCondition` asks for one finite Laurent polynomial in the three variables. For each pair of unitary auxiliary variables it requires absolute integrability on the product of the group and compact averaging spaces and equality after multiplication by the given factor for all sufficiently small nonzero central parameters. The absolute bound of §3 of the article is valid before compact averaging. The compact vector in [Principal.lean](adic/Principal.lean) uses the norm of the bottom row in each special linear factor. For an upper triangular matrix times an integral compact matrix this row has norm $5^m$ in the first factor and $5^n$ in the second, by right invariance. The character correction gives the compact vector and its dual used above.

The theorem `BKN.Five.circleFails` already rules out the reduced test using only $|Y|=|Z|=1$. The theorem `BKN.Five.groupWitness` obtains a single compact clopen witness simultaneously for all characters on any closed coordinate model satisfying `MonicCoordinates` with a lift of the group. [FiniteModel.lean](adic/FiniteModel.lean) proves compactness over the box from the coordinatewise monic equations. The group theorem assumes a left-invariant $s$-finite measure with measurable multiplication, a probability measure concentrated on the compact subgroup, and the stated Iwasawa formula for all integrable right $K$-invariant test functions supported in $|z|\le1$. The density in that formula is $5^{2(m+n)}$. After inserting the normalized vector this gives $5^{m+n}$.

## Final test without a measure or model hypothesis

The intermediate theorem [noCentralInclusion](adic/MinimalLevi.lean) uses an explicit presentation. The earlier theorem `groupWitness` keeps hypotheses for reuse in other coordinate models. Its measure hypotheses are discharged in [Canonical.lean](adic/Canonical.lean). [NormalModel.lean](adic/NormalModel.lean) takes the regular functions on $G$ generated by the central coordinate, its inverse and the two sets of matrix entries. Among them it takes every function satisfying a monic equation over the five projected blocks. Imposing all polynomial relations on their joint evaluations gives a closed set in a product of copies of $\mathbb Q_5$. The monic equations hold there by construction. The inverse image of the integral box is compact even with all these additional coordinates.

Here is the algebraic identification used to read the theorem. Group points are Zariski dense by the parametrization of the big cell over an infinite field. Hence the two algebras of polynomial functions just used are the coordinate ring $B$ of $G$ and the coordinate ring $A$ of the affine image closure. Since $B=A[1/z]$ and $B$ is normal, the elements of $B$ integral over $A$ form the entire integral closure in the common fraction field. Evaluation subject to all polynomial relations gives the rational points of its spectrum. Finiteness of the normalization gives a finite generating sublist, with all other coordinates polynomial in those generators, hence the topology agrees as well.

Theorem `haarIwasawa` is proved by partition into disjoint right compact orbits. In the additive parameter plane their fibers are rectangles of measure $5^{-2(m+n)}$. Theorem `absolute_of_scalar` passes from absolute convergence of the scalar matrix coefficient in (S1) to absolute convergence before compact averaging. It applies the same scalar test at $X'=|a||X|/a$, $Y'=Z'=1$, where the character-cancelled integrand is the norm of the original one. Theorem `necessary_scalar` checks that the chosen sections qualify for the general normalized upper-triangular test in `MinimalLevi`, including the two weight lists and the product of Tate factors. This gives one failed test for every smooth character.

## Normalization and Borel tests

The final [counterexample](adic/Symmetric.lean) also proves the algebraic assertions about the given rings. [Normalization](adic/Normalization.lean) proves `IsIntegralClosure` in a field shown to be a fraction field of the projected algebra. The five symmetric blocks and the entire tensor algebra coming from the two weight strings generate this algebra. [AlgebraPoints](adic/AlgebraPoints.lean) identifies the group with the nonzero locus of the central coordinate and the earlier explicit space with the algebra points, topologically.

The final spectral test quantifies over all smooth unitary characters of the split minimal torus and over compact-picture vectors. It allows separate regions satisfying (C2) for integrability and regularity. The polynomial is an element of the group algebra of the exponent lattice. The determinant uses diagonal substitution on the two homogeneous polynomial spaces and the unit-invariant lines. [Counterexample](adic/Counterexample.lean) proves that the two tests imply the earlier `MinimalLevi` predicate and rules them out for a single indicator after every smooth twist.

The interpretation in the general language of HY uses the customary algebraic group and split torus identifications in §8. See [the review](Review.md) for the exact boundary of formal verification.
