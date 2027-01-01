# Central twists for an irreducible highest weight

**Model ID:** GPT-6 (exact ID unavailable)

This is a written argument with external inputs. It has not been formalized in Lean. It concerns [Hsu–Yao v2](https://arxiv.org/pdf/2607.28507v2) (HY), Conjecture 1.6, p. 4, and Conjecture 7.4, p. 57. It complements [the two-ray obstruction](CentralTwist.md). We make no priority claim.

## Conclusions and conventions

1. For **split** $G$ and **irreducible algebraic** $\rho$ on $\widehat G$, extended trivially on the Weil group, the integral Cartan indicator admits the predicted shift in the minimal unramified test. This computation covers non-simply-connected lattices. Every admissible smooth twist agrees with the predicted one on the highest-weight cocharacter. This determines the twist among powers of $|\nu|$, as a character.
2. For all compactly supported locally constant functions, we prove the shifted inclusion under the Jacquet comparison (J) and the external inputs below. This argument does not assume locality. It uses neither inversion on a boundary degeneration nor the full-face multiplier condition (Q). Its scope includes the general linear case with the ordinary segment and parameter inputs in [Jacquet.md](Jacquet.md).
3. Uniqueness among arbitrary smooth characters is a different question from uniqueness among powers of $|\nu|$. Section 6 gives an elementary split torus example. Section 7 explains how a nontrivial Weil action can prevent existence even for an irreducible representation of the whole $L$-group. That example is reducible on the connected dual group.

In §§1–5 take $F$ a finite extension of $\mathbb Q_p$, residue cardinality $q$, uniformizer $\varpi$, and $K$ the split hyperspecial subgroup. Fix a positive system for a split maximal torus $T$ of $G$. Use $\eta=\eta_G$ for the half-sum of positive roots, $W$ for the Weyl group, $\Lambda=X_*(T)$, and $\lambda\in\Lambda$ for the dominant highest weight of $\rho$. Assume HY (G), so $d(\mu)=\langle\nu,\mu\rangle$ equals one on the weights. Set
$$
 C=\mathbb R_{\ge0}\operatorname{conv}(W\lambda),\qquad
 h=\langle\eta,\lambda\rangle,\qquad t=q^{-1}.
$$
We use the convention that the multiplier is $|\nu|^h$, or equivalently that the space on the right in HY is multiplied by $|\nu|^{-h}$.

We use the split normal monoid construction of HY §7, ordinary highest-weight theory and the split Cartan and Iwasawa decompositions. For §§4–5 the external representation-theoretic inputs are the spherical $L^2$ Plancherel formula for split semisimple groups (the absolutely continuous measure on the compact unitary torus modulo the Weyl group, and separation of those orbits by the spherical Hecke algebra), HY (LLC3), (LLC4) and the Laurent dependence in (2.10.3), the usual compatibility of parameters with restriction to a split central torus (in particular with central characters), and (J) of [Jacquet.md](Jacquet.md) on all relevant Levi groups and faces. For the deep matrix-coefficient comparison we give the compact averaging argument in §5. We do not postulate universal duality for arbitrary Weil actions.

## 1. Integral points and the analytic hypotheses

Use a finite list of dominant weights as in HY (7.0.1), with Weyl orbits generating the integral monoid $C^\vee\cap X^*(T)$, choosing $K$-stable weight lattices from split integral highest-weight models. Take the inverse image in the normalization of the condition that every matrix in the list is integral. Its indicator $f_0$ is compactly supported and locally constant, since normalization is finite. Indeed extra integral coordinates satisfy monic polynomials with bounded coefficients over the indicated compact set. The ultrametric inequality bounds their roots. On the group one has
$$
 f_0(k\mu(\varpi)k')=1_{\mu\in C}.
$$
Each torus weight in the coordinate list must have nonnegative pairing with $\mu$. These inequalities give precisely $C$ since the extremal weights in the list generate its dual cone. Compact factors preserve the lattices on both sides.

For any compact subset of the monoid, the dominant Cartan vectors $\mu$ of its group points have pairings bounded below with each fixed character in $C^\vee$. This follows by applying the compact groups first, then using the toric closure. In particular $d$ is bounded below and $\|\mu\|\le c(1+|d(\mu)|)$ for a fixed constant $c$, by applying this to $N\nu\pm\beta$ for a basis of characters $\beta$ and large $N$. Thus each degree shell is compact on the support.


For $\phi\in C_c^\infty(X_\rho(F))$, the function $|\nu|^h\phi$ on $G(F)$ is uniformly smooth by compactness and continuity of both group actions. It satisfies the analytic conditions of HY §§4.2–4.3. Here are details. A degree $j$ shell has volume at most $q^{O(1+|j|)}$ by the Cartan bound, the polynomial count of Cartan vectors and the double-coset volume estimate of HY §2.3. The Iwasawa heights of $kg$ for $k\in K$ on such a shell are $O(1+|j|)$ as well. For the minimal Borel write $kg=tu k'$ with $u$ positive unipotent. Apply $(kg)^{-1}$ to a highest-weight vector in a representation with $K$-invariant lattice norm. Its norm measures the inverse absolute value of the highest weight on $t$ up to a constant. The Cartan bound controls the operator norm and inverse norm, and dominant weights span the character space. Passing to a parabolic projects those heights. Thus for a compact-picture test at a parameter of real part $s\nu+\xi$, with $\xi$ in a fixed complement, the absolute matrix coefficient is bounded by
$$
 c_{v,w} q^{-sj + A(1+\|\xi\|)(1+|j|)}.
$$
Indeed the inducing discrete representation is unitary and both compact-picture vectors are bounded, with the modulus and the twist bounded by these heights. Taking $s>B(1+\|\xi\|)$ for large $B$ gives (S1) on a positive cone in HY Definition 2.6. The Harish-Chandra spherical function is bounded below there on the shells by $q^{-O(1+|j|)}$ by the same height bound in its positive compact integral. The log norm grows at most linearly in $1+|j|$. Hence every sufficiently large additional positive power of $|\nu|$ gives the Harish-Chandra bounds.

## 2. Exact spherical series

Use the normalized Satake transform of [Spherical.md](Spherical.md), §1, equations (2)–(4), with [Haines–Kottwitz–Prasad](https://arxiv.org/pdf/math/0309168v3), Theorem 5.6.1. Write $x^\mu$ for monomials in $\mathbb C[\Lambda]$, $\Delta$ for the simple roots and
$$
 A=\prod_{\alpha>0}\frac{1-tx^{-\alpha^\vee}}{1-x^{-\alpha^\vee}},\qquad
 E=\left\{\gamma\in\Lambda:\ \gamma=\sum_{\beta\in\Delta} r_\beta\beta^\vee,\quad 0\le r_\beta<1\right\},
 \qquad B=\frac{\sum_{\gamma\in E}t^{\eta(\gamma)}x^{-\gamma}}
 {\prod_{\beta\in\Delta}(1-tx^{-\beta^\vee})}.
$$
In particular $B$ sums **every** lattice point in the real nonnegative simple-coroot cone with coefficient $t^{\eta(\gamma)}$ at $x^{-\gamma}$. The lattice here is $\Lambda$ intersected with the real span of the coroots. It can properly contain the integral coroot lattice and be smaller than $\ker d$. For $G=\mathbb G_m\times\mathrm{PGL}_2$ with $\lambda=(1,1)$ in the fundamental coweight coordinate, $E$ has semisimple coordinates $0,1$ because the simple coroot has coordinate $2$. The degree-one section contains $(1,0)$ too, regardless of the class of the highest weight modulo the coroot lattice.

Let $H_j$ be the transform of $1_{d=j}|\nu|^h f_0$ for $j\ge0$. We claim
$$
 H_j=\sum_{w\in W}w(x^{j\lambda} A B).
 \tag{1}
$$
The sum on the right is an invariant Laurent polynomial. Indeed $AB$ has just the Weyl denominator $\prod_{\alpha>0}(1-x^{-\alpha^\vee})$ left after cancellation. Multiplying numerator and denominator by the monomial for the half-sum of positive coroots turns the summation into an alternant divided by the Weyl alternant. The Weyl character formula gives Laurent polynomials, with singular alternants zero. This argument may be performed in the enlarged lattice adjoining that half-sum. Since the numerator belongs to its coset modulo $\Lambda$, the quotient belongs to $\mathbb C[\Lambda]$.

For an invariant Laurent polynomial the coefficients at dominant exponents after division by $A$ determine it. For a transform these are $q^{\eta(\mu)}$ times the function values at $\mu(\varpi)$ by the cited inversion formula. Divide the right side of (1) by $A$ and expand along negative coroots. At dominant $\mu$ the identity term gives $t^{\eta(j\lambda-\mu)}$ if $j\lambda-\mu$ is in the real positive coroot cone, zero otherwise. By the dominant-chamber description of a Weyl orbit polytope this condition is precisely $\mu\in j\operatorname{conv}(W\lambda)$. Indeed the inequalities against every dominant linear functional characterize that cone difference and suffice to test all supporting directions by Weyl conjugacy. This is the desired answer.

For $w\ne1$ set $\xi=\eta-w\eta$. It is nonnegative on the dominant chamber, and $\xi(w\lambda)\le0$. In $w(A)/A$ the factors are
$$
 \frac{t-x^{-\alpha^\vee}}{1-tx^{-\alpha^\vee}}
 \qquad(\alpha>0,\ w^{-1}\alpha<0).
$$
For each simple $\beta$ with $w\beta=-\alpha<0$, combine this factor with $(1-tx^{\alpha^\vee})^{-1}$ from $w(B)$. This gives $-x^{-\alpha^\vee}/(1-tx^{-\alpha^\vee})$. Including the corresponding part of $w(x^{-\gamma})$ yields a shift by $-(1-r_\beta)\alpha^\vee$ before further negative multiples. Every inversion coroot pairs strictly positively with $\xi$. For $w\beta>0$ the contributions are negative multiples, possibly fractional, of $w\beta^\vee$, with $\xi(w\beta^\vee)=\eta(w\beta^\vee)-1\ge0$. Each nonidentity element inverts some simple root. Hence every resulting exponent has strictly negative $\xi$-value and cannot be dominant. This proves (1), including for singular $\lambda$.

With a separate degree variable $z$, finite geometric summation in the fraction field now gives
$$
 \prod_{\zeta\in W\lambda}(1-zx^\zeta)
 \sum_{j\ge0}H_j z^j\in\mathbb C[\Lambda][z],
 \tag{2}
$$
where the orbit is a set. The fraction-field argument proves vanishing in high degrees and the coefficients are Laurent polynomials already. The displayed product divides the full inverse torus factor. Also $H_j$ is supported in $j\operatorname{conv}(W\lambda)$ and $[x^{j\lambda}]H_j=1$. For support, expand each Macdonald summand of each contributing Cartan double coset in negative coroots. Every exponent is below some Weyl translate of that Cartan vector. Invariance and the preceding dominant-chamber description give the assertion. The top coefficient follows by division by $A$ since no larger exponent contributes.


## 3. Necessary value of the twist

Suppose $\theta$ is a smooth character of $G(F)$ and $\theta f_0$ satisfies (S2), with the convergence hypotheses. Then
$$
 \theta(\lambda(y))=|y|^h\qquad(y\in F^\times).
 \tag{3}
$$
The character kills every split root group by conjugation by torus elements. Thus it also kills all coroot images, which are products of root elements. In the minimal torus test take the unitary character $\sigma$ inverse to $\theta$ on $T(\mathcal O_F)$ and trivial on the chosen uniformizer lattice. Take vectors $v(k)=\theta(k)^{-1}$ and $w(k)=\theta(k)$ in the compact picture and its dual. For variable unramified character $x$, multiplying their normalized coefficient by $\theta(g)$ gives the usual spherical coefficient at the unramified character $\sigma x\theta|_T$, directly by the Iwasawa formula. Thus the shell polynomial is $H_j$ with each coefficient at $\mu$ multiplied by $q^{jh}\theta(\mu(\varpi))$.

All weights differ from $\lambda$ by integral coroots. If $\theta\circ\lambda$ is ramified, the inverse torus factor is $1$ and infinitely many nonzero top coefficients contradict (S2). Otherwise the factor is $\prod_{\mu}(1-zx^\mu)$ over the multiset of weights. On the exposed ray $(j,j\lambda)$ the product with the test series has coefficient $a^j-a^{j-1}$ for $j>0$, where $a=q^h\theta(\lambda(\varpi))$. Indeed every summand must use that vertex on every positive-degree factor and the highest weight has multiplicity one. These coefficients must eventually vanish, proving (3). Here polynomiality of the product as a formal degree series follows from (S2) by testing at every unitary $x$ and sufficiently small $|z|$ in (S1), and comparing Laurent coefficients. This proves uniqueness within powers of $|\nu|$ as characters since $\nu\circ\lambda$ is the identity.

## 4. Test functions along the full-face orbit

We next establish (S2) for $\phi=f_0(\psi\circ p)$ with the shift $|\nu|^h$, using the quotient $p$ described below. This step does not require (J).

Call a simple component active if $\lambda$ has nonzero semisimple projection to it. Write $H$ for the connected split normal subgroup with torus $T_H$ of cocharacter lattice $\Lambda\cap\operatorname{span}_{\mathbb R} C$. The span consists of the active coroot spaces and the line generated by the Weyl average of $\lambda$. Indeed the moving part in each active component spans its irreducible reflection representation. Take the corresponding saturated subtorus and the active root groups, and put $D=G/H$. As in [Asymptotics.md](Asymptotics.md), §4, the quotient $p:G\to D$ extends to $X_\rho$, and the toric idempotent $e_C$ acts as the identity on representations factoring through $D$ and zero on the other extending irreducibles. Hence its orbit is a section $j:D(F)\to X_\rho(F)$, $j(p(g))=ge_C$. Surjectivity and local sections on points follow from the split torus quotient with connected kernel and the inactive root groups, using the big cell and translations. Thus $j$ is continuous, and the orbit is closed as the fixed set of $j\circ p$. The idempotent belongs to the group closure by taking powers of a cocharacter in the relative interior.

For any $\phi\in C_c^\infty(X_\rho(F))$, subtract a finite sum of translates of $f_0(\psi\circ p)$ with $\psi\in C_c^\infty(D(F))$ so that the remainder vanishes along this entire orbit. In fact $f_0(e_C)=1$ by §1. At every point of the compact support of $\phi\circ j$ some translate of $f_0$ is one in a neighborhood. Refine by disjoint compact opens on $D(F)$ and take the corresponding restrictions of $\phi\circ j$ pulled back by $p$, adjusting $\psi$ by translation as necessary. Translation of any shifted group function preserves the desired conclusion since it changes the shift by a constant and translates the vectors in the test. Equivalently work in each fixed unitary test with the single degree variable as below.

For $\phi=f_0(\psi\circ p)$, the image of the group support lies in $p(K)$ by §1. Write $K_H=K\cap H(F)=H(\mathcal O_F)$, using compatible split models. Its normality in $K$ is immediate. The Cartan decomposition of $H$ embeds into that of $G$ with the same dominant representatives. Integrate over $p(K)$ with lifts $k\in K$, then over $y\in H(F)$ at $g=yk$, by quotient integration. One can also use normalized pushforward measure from $K$ over $p(K)$. Here $d(yk)=d(y)$ and $f_0(yk)=f_0(y)$, the Cartan indicator for $H$. Since this test is bi-$K_H$-invariant, project both vectors to $K_H$-invariants.

Fix a unitary test $\pi=\operatorname{Ind}_Q^G(\sigma\chi)$ from a standard Levi $L$. If $L$ contains any active root, $\sigma\chi$ has no $L\cap K_H$-fixed vector. Here is a justification. Choose a positive-rank active simple factor of the derived group of $L$ and let $B_1$ be its simply connected cover. With a complementary connected centralizing reductive factor $B_2$ including the connected center, the product maps to $L$ by a central isogeny. Its map on $F$-points is open with finite kernel, and the hyperspecial of $B_1$ maps inside $L\cap K_H$. A putative fixed vector is fixed also by a small compact open in $B_2$. The simultaneous fixed space is finite dimensional by admissibility and stable under the commutative spherical Hecke algebra of $B_1$. Choose a nonzero simultaneous eigenvector. Its diagonal coefficient restricted to $B_1$ is square integrable. Indeed pull back square integrability modulo center through the induced open finite-kernel map of groups modulo centers, then integrate in the second factor over the image of a compact open fixing the vector. The center of $B_1$ is finite. This gives a nonzero square-integrable bi-hyperspecial spherical eigenfunction on $B_1$, impossible by the atomless spherical Plancherel formula in positive split semisimple rank. In the induced compact picture, a $K_H$-fixed function takes values fixed by $L\cap K_H$ at each $k\in K$ by normality, so this case contributes zero.

Otherwise $L\cap H=T_H$ is central in $L$, $Q\cap H$ is the standard Borel of $H$, and the moduli agree on $T_H$. Let $\omega$ be the character of $T_H(F)$ on $\sigma\chi$. Unless it is unramified the same invariance gives zero. For an unramified $\omega$ the compression of $\pi(y)$ to $K_H$-fixed vectors is scalar, equal to the ordinary spherical function $\Omega_\omega(y)$ of $H$. Indeed for an invariant vector $v$ and $x\in K$ evaluate
$$
 \int_{K_H}v(xu y)\,du
 =\int_{K_H}v(u'(xyx^{-1})x)\,du'
 =\Omega_\omega(y)v(x).
$$
The last equality follows by Iwasawa in $H$ and normality of $K_H$. Conjugation by $x$ preserves each $H$-Cartan double coset by uniqueness in $G$. Therefore the integral on each degree shell is a fixed scalar, independent of degree, times the spherical polynomial $H_j(\omega)$ of §2 for $H$. The scalar incorporates the integral of $\psi(p(k))$ against the remaining compact coefficient. On $T_H$ the half-root sum of $H$ agrees with $\eta$, and the orbit and the cone are unchanged.

The representation restricted to $\widehat L$ factors through $\widehat{T_H}$ because the inactive roots act trivially and every weight lies in $X_*(T_H)$. More explicitly its weight characters descend through the dual torus map and are trivial on the derived group of $\widehat L$. The parameter projected to that dual torus corresponds to $\omega$ by the stated central-character compatibility. Thus the inverse factor contains the extremal product in (2) evaluated at $\omega$. This proves Laurent finiteness after multiplication by the inverse factor for each unitary test, and hence (S2) by the shell comparison in §5. In particular no decomposition of the lattice into a direct sum of a central lattice and a coroot lattice was used.


## 5. Proper faces and induction

We prove $|\nu|^h C_c^\infty(X_\rho(F))|_{G(F)}\subseteq\mathcal S_\rho$ by induction on $\dim\rho$. Section 1 leaves (S2). We recall the shell criterion of [Jacquet.md](Jacquet.md). For a test as in §4 with fixed compact-picture vectors let $I_j(\chi)$ be the integral on degree $j$, including the shift, and let $D_\chi(z)$ denote the inverse factor at the twist $z^{v\circ\nu}$. It suffices to show
$$
 D_\chi(z)\sum_j I_j(\chi)z^j\in\mathbb C[z,z^{-1}]
 \tag{4}
$$
for generic unitary $\chi$. Indeed the product has a common lower bound on degrees and Laurent polynomial coefficients in $\chi$ by compact shells, the compact picture and HY (2.10.3). If infinitely many were nonzero, a unitary point outside their countably many proper zero sets and the exceptional algebraic sets would contradict (4) by Baire. Thus there is a Laurent polynomial identity in the entire twist family. Taking $z=1$ in the finite product identity interpreted on the absolute convergence cone gives (S2). Conversely, in applying (S2) to smaller groups, the formal product identity holds also at nonunitary parameters by Laurent polynomial continuation from unitary ones.

Subtract the full-face terms by §4. On the compact group-support closure left over use the neighborhoods in [Asymptotics.md](Asymptotics.md), §3. Only the geometric argument there is needed. Group neighborhoods with compact closure inside the group contribute finite Laurent polynomials. The other neighborhoods, up to two-sided translation, are at idempotents of nonzero proper faces. The following specifies the reduction on such a neighborhood.

Choose an anti-dominant integral exposing character $b$ as there, averaged over the face stabilizer before Weyl conjugation. Let $M$ have the simple roots annihilated by $b$, $P=MU$ contain the positive Borel, $\bar P=M\bar U$ be its opposite, and $\delta=\delta_P$. The face contains $\lambda$, since $b$ is minimal there among the weights. The zero-height subspace $R$ is an irreducible $\widehat M$-representation of highest weight $\lambda$. Indeed in generating from a highest-weight vector by simple lowering operators, every lowering outside $M$ strictly increases $b$-height. The vectors of height zero are precisely the span generated by Levi lowerings, a single highest-weight summand by complete reducibility. Its cone is the face and its dimension is strictly smaller. Write $h_M=\eta_M(\lambda)$.

On group points near the idempotent we have $g=u m\bar u$, with $u,\bar u$ arbitrarily close to the identity, $v(b(m))=0$, and the $M$-dominant Cartan exponent $\mu$ of $m$ satisfying $\alpha(\mu)$ arbitrarily large for every simple root outside $M$. These are the chart and depth assertions of the cited §3. For fixed unitary $\chi$ and fixed vectors we take the neighborhood small enough that the unipotents belong to compact opens $U_0,\bar U_0$ fixing the corresponding sides of the coefficient. We also impose the depth needed for
$$
 \langle\pi(m)v,w\rangle=\delta(m)^{1/2} c_{r_P\pi}(m)
 \tag{5}
$$
with one fixed smooth coefficient of the normalized Jacquet module.

Here is the averaging proof of (5). Choose a principal congruence subgroup $J$ fixing both vectors and write $J_U,J_M,J_-$ for its intersections with $U,M,\bar U$. Normalized averaging satisfies $e_J=e_{J_U}e_{J_M}e_{J_-}$ and the reverse factorization by the two split big cells applied to congruence kernels, or by counting on each finite congruence quotient. Let $p_U$ be the unnormalized coinvariant projection. Choose a central element $a$ of $M$ strictly contracting $U$ by a cocharacter positive on the omitted simple roots. For sufficiently large $n$, $e_J\pi(a^n)$ on the finite-dimensional $\pi^J$ kills the kernel of $p_U$ there. Each element of a basis of that kernel is a finite sum of $U$-differences, whose group elements are conjugated inside $J_U$. Fix such $n$. For $m$ sufficiently deep put $m'=a^{-n}m$. Then $(m')^{-1}J_- m'\subseteq J_-$ by the root group scalings and normalization by $K_M$. Thus $\pi(m')v$ is $J_-$-fixed. The factor $e_J\pi(a^n)$ absorbs $e_{J_U}e_{J_M}$ on its right, giving
$$
 e_J\pi(m)v=e_J\pi(a^n)e_J\pi(m')v,\qquad
 p_U(e_J\pi(m')v)=e_{J_M}\pi_U(m')p_U(v).
$$
Compose $w$ with the first two operators on the right of the first equality. Its restriction to $\pi^J$ factors through $p_U$. Extend this functional to the quotient and compose with $e_{J_M}$ to make it smooth. Absorb $a^{-n}$ into the functional. This gives a coefficient of the unnormalized action, proving (5) after normalization.

Use a finite disjoint compact open refinement for this fixed test and write $\phi$ for a localized term after translating back. The inclusion of $M$ extends to $\iota:X_{R,M}\to X_\rho$ by the weight criterion in the cited §3. On the big cell Haar density is proportional to $\delta(m)^{-1}du\,dm\,d\bar u$. Combining it with (5) gives the Levi integral on each shell with coefficient $c_{r_P\pi}$ and function $|\nu|^{h_M}\Phi$ where on $M$
$$
 \Phi(m)=|\nu(m)|^{h-h_M}\delta(m)^{-1/2}
 \int_{U_0\times\bar U_0}\phi(u\,\iota(m)\,\bar u)\,du\,d\bar u .
 \tag{6}
$$
The factor outside the integral extends as a locally constant invertible function on $X_{R,M}(F)$. The rational character in additive notation is $(h-h_M)\nu-(\eta-\eta_M)$. It annihilates $\lambda$ and the Levi coroots, hence the whole face. Clear denominators, extend the character and its inverse by the monoid weight criterion and take the appropriate root of the absolute value.

The integral extends locally constantly by the same formula on the Levi monoid, by compactness of the integration groups. Its support on $M(F)$ has compact closure in that monoid. Indeed the group points in question lie in a compact subset of $X_\rho(F)$ after multiplication on both sides by compact sets and satisfy $v(b(m))=0$. For each integral torus character $\beta$ nonnegative on the face we have $\beta+Nb\in C^\vee$ for large $N$, by checking the finitely many rays. Accordingly the pairings of $\mu$ with $\beta$ are bounded below by §1 and $b(\mu)=0$. Applying this to a finite generating set of the dual face monoid bounds all the toric coordinates in $X_{R,M}$. Compact Cartan factors give the assertion. We may therefore multiply the extension by a compact open cutoff equal to one on this closure. This proves that (6) comes from a compactly supported locally constant function on $X_{R,M}(F)$.

Induction gives (S2) for this shifted Levi function. Apply (J) with opposite names of parabolics, since $b$ is anti-dominant here. It expresses the Jacquet coefficient as a sum of test coefficients with inverse factors dividing $D_\chi(z)$. Therefore (4) holds for the localized term. Translation shifts the degree by a fixed integer and only changes the vectors and a scalar. Summing the finite partition proves (4). If there are no nonzero proper faces, §4 and the group pieces already suffice. This completes the conditional induction.


## 6. Other meanings of uniqueness

In fact (3) classifies **all** smooth characters giving the inclusion under the same inputs. Here are the changes in the sufficient direction. Write $\theta=|\nu|^h\kappa$ with $\kappa\circ\lambda=1$. Then $\kappa$ is trivial on every weight cocharacter by the root-group argument of §3. It has finite-order restriction to $H(F)$ since $W\lambda$ generates a lattice of finite index in $X_*(T_H)$ and the remaining generators are root groups. Thus $|\kappa|$ factors continuously through $D(F)$, so is bounded on the group part of each compact subset of $X_\rho(F)$. The bounds in §1 are unchanged.

Repeat the induction for these twists. In §4 use $\pi\otimes\kappa$ in the group coefficient, leaving the **original** inverse factor in (4). The active-root exclusion still holds, since $\kappa$ pulls back trivially to $B_1(F)$, generated by root groups, and a small enough compact open in the complementary factor still fixes a putative vector for the original action. In the remaining case replace $\omega$ in the compact averaging calculation by $\omega\kappa|_{T_H}$. If this character is unramified then $\omega$ on each weight cocharacter is already unramified and unchanged, so (2) still supplies a divisor of the original inverse factor. The compact integral in $k$ absorbs the extra character there. In §5 the character is trivial on both unipotent groups. Carry $\kappa|_M$ into the inductive multiplier on the Levi along with $|\nu|^{h_M}$. The highest cocharacter is still $\lambda$, so the inductive hypothesis applies. This proves sufficiency.

Two illustrations clarify the possible ambiguity of the word “central”.

* On $\mathbb G_m^2$ with $\rho(x,y)=x$ and $\nu$ the first coordinate, the monoid is $\mathbb A^1\times\mathbb G_m$. Every smooth character of the second coordinate can be inserted, even among unramified twists, because multiplication by it preserves the entire compact test space. This also follows directly by geometric summation in the first coordinate near zero.
* On $\mathbb G_m\times\mathrm{PGL}_2$ with $\rho=\widehat z\otimes\mathrm{std}$, $\nu=z$ and $\lambda=(1,1)$ as in §2, every quadratic character $\epsilon$ gives
$$
 \kappa(z,[A])=\epsilon(z)\epsilon(\det A).
$$
It is well defined since a scalar change of lift multiplies the determinant by a square. It kills $\lambda(F^\times)$ because the fundamental coweight is represented by $\operatorname{diag}(y,1)$. The two weights generate an index-two lattice in the full cocharacter lattice. Here $D$ is trivial, yet such a character need not be trivial on the group. This is a smooth character example, not necessarily an element of HY's connected unramified twist torus. In particular $\kappa$ need not itself extend to a locally constant function at the zero of the monoid. The classification concerns the shifted restrictions to the group.

The second illustration uses the stated inputs, including (J), as supplied for projected general linear parameters in [TypeA.md](TypeA.md). Both examples leave uniqueness among powers of $|\nu|$ intact.

## 7. A split torus and nontrivial Weil action

If the Weil action in HY §2.9 is allowed in full, consider $F=\mathbb Q_5$, $G=\mathbb G_m$, $\nu=\mathrm{id}$, and
$$
 \rho(z,w)=z\,\tau(w),
$$
where $\tau$ is the standard two-dimensional irreducible representation of $S_3$ pulled back through a Galois quotient of $W_F$. One such quotient comes from the splitting field of $X^3-5$. The polynomial is Eisenstein and its discriminant $-27\cdot25$ is nonsquare because $-27$ is nonsquare modulo $5$. The Weil group maps onto the finite Galois group by density. This representation is tempered in the sense of §2.9, satisfies (G), and is irreducible on the full $L$-group. Its restriction to the connected dual consists of two copies of weight one. HY §7 therefore gives $X_\rho=\mathbb A^1$.

For every character $\chi$ of $W_F$, $\chi\otimes\tau$ remains irreducible of dimension two. Its inertia invariants form a stable subspace. If nonzero, the whole representation would factor through the cyclic quotient by inertia, impossible for an irreducible two-dimensional complex representation. Hence every local factor is one with the actual correspondence of HY (LLC1) and §2.10. In the test of the integral indicator against any smooth twist $\theta$ take a unitary character inverse to $\theta$ on units and trivial on $5$. With multiplicative unit volume one the series is
$$
 \sum_{j\ge0}(\theta(5) z)^j=(1-\theta(5)z)^{-1}.
$$
It is never Laurent polynomial. Thus there is no such twist. This uses the actual Weil action in the determinant. A formula that merely permutes two weight lines cannot model this irreducible $S_3$-action by a permutation representation, since that would have a fixed line. In particular one cannot apply the split permutation-weight argument of HY §6 indiscriminately.

This example uses the literal tempered representation condition and ordinary torus parameters. As explained in [TARGET.md](TARGET.md), universal (LLC5) for arbitrary auxiliary Weil actions is incompatible with ordinary parameters. The example does satisfy the duality identity for this specific $\rho$ since $\tau$ is self-dual. It makes no claim against an interpretation requiring irreducibility on the connected dual with trivial Weil action.

## Source checkpoints

* HY v2 PDF SHA-256 fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17, layout text 9fc895bc42ee8dd69b16e90a1bc252838d118508368bbc317266e4f69793da7c.
* Haines–Kottwitz–Prasad v3 text SHA-256 9446c82a25b9320a3c3cef8ab8bdb9bc26ba5b88d654625b08476169e6b6a2ba.
* The geometric and representation-theoretic dependencies are specified in the linked notes. Section 5 requires (J) on the indicated faces. [G2.md](G2.md) explains the limitation of the stronger unrestricted version of (J).

