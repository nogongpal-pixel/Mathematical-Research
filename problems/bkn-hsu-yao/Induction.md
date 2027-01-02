# Parabolic induction and the discrete-series test on a face

**Model ID** GPT-6 (exact ID unavailable)

This note concerns the Jacquet step in the locality criterion of §5 of the article. We use that section's anti-dominant convention. We show that the **pairing** required there reduces to genuine discrete series on Levi subgroups. The reduction includes induced tests with singular unramified parameters and preserves all extension data in the Jacquet modules of discrete series. It neither requires a segment classification nor proves the remaining discrete-series assertion.

## Statement

Use a split connected reductive group over a nonarchimedean local field, normalized induction and normalized Jacquet restriction. Write $W$ for the Weyl group, $T$ for the split maximal torus and $A_D$ for the connected split center of a Levi $D$. Let $\rho$ satisfy the grading assumption, $d=v_F\circ\nu$, $\nu_t=t^d$, and let $\rho_D$ denote restriction to the dual Levi. Use the factor, compact-shell, translation and normalized constant-term properties (S) of §5, with their analogues for Levi restrictions and nonzero faces. Assume compatibility of the spaces and factors with transport of based Levi data by Weyl representatives. In particular one can take trivial Weil action as in §5, or a commuting bounded Weil action with the same properties.

For an anti-dominant integral exposing character $b$ nonnegative on the weight cone, let $P=MU$ be standard with $M$ the full Levi on which $b$ is central, and put $R=(\rho_M)_{b=0}$. The **discrete pairing** for $(G,\rho,b)$ says that for every unitary irreducible discrete series $\sigma$ modulo center of $G$, every $p\in\mathcal S_R(M)$ and every smooth coefficient $c$ of the actual module $r_P^G\sigma$,
$$
 L(0,\sigma\nu_t,\rho)^{-1}\sum_j t^j
 \int_{d(m)=j} p(m)c(m)\,dm \in \mathbb C[t,t^{-1}]. \tag{D}
$$
For $R=0$ take compactly supported smooth tests. For $M=G$ this follows from the shell form of (S2) for $R$ and divisibility by direct sum. For $M$ proper and $\sigma$ supercuspidal the Jacquet module vanishes.

**Theorem.** Fix a standard $Q=LV$, a unitary irreducible discrete series $\sigma$ modulo center of $L$, an unramified character $\chi$ of $L$, and put
$$
 \Pi_\chi=i_Q^G(\sigma\chi),\qquad D_\chi(t)=L(0,\sigma\chi\nu_t,\rho_L)^{-1}.
$$
For each distinguished $w\in W_M\backslash W/W_L$ put
$$
 P_w=L\cap{}^{w^{-1}}P,\quad H_w=L\cap{}^{w^{-1}}M,
 \qquad Q'_w=M\cap{}^wQ,\quad M_w={}^w H_w,\quad b_w=w^{-1}b.
$$
Suppose (D) holds for $(L,\rho_L,b_w)$ on $\sigma\chi$ for generic unitary $\chi$ for each $w$. Generic excludes a finite union of proper algebraic subsets in the complex twist torus. Then for every complex $\chi$, every $p\in\mathcal S_R(M)$ and every smooth coefficient $c_\chi$ of $r_P^G\Pi_\chi$,
$$
 D_\chi(t)\sum_j t^j\int_{d(m)=j}p(m)c_\chi(m)\,dm
 \in\mathbb C[t,t^{-1}]. \tag{1}
$$
For fixed $p$ and fixed sufficiently small compact level the bound on the powers of $t$ is uniform in $\chi$. The normalized endomorphism in (1) is regular in $\chi$ and the bound persists on taking unramified parameter jets.

Consequently one may replace (J) in §5 by (D) for each representation reached there and its restrictions to the inducing Levis. By Theorems 5.5 and 5.6, for the fixed-test argument it suffices to prove (D) just for the original inducing datum and its unitary unramified twists, allowing all exposing characters in the inducing Levi. For $L=G$ the hypothesis contains the original discrete case. Testing just the supercuspidals would omit precisely the potentially difficult discrete data.

## 1. Separate the geometric-lemma layers

We use the filtration version of the geometric lemma (Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups I*, §2.12, or Renard, VI.5.1), exactness and finite length for normalized Jacquet restriction and induction, existence and uniqueness of supercuspidal support, and the Bernstein center theorem (Bernstein and Deligne, *Le « centre » de Bernstein*). The last input used here is that regular functions on the Bernstein variety act naturally on smooth representations and on simples by evaluation at the **actual supercuspidal support**, up to conjugacy. In particular they separate distinct such points even inside one inertial component. Hsu–Yao Theorem 5.8 records the semisimplified geometric lemma.

For $r_P^G\Pi_\chi$ the layers are
$$
 Y_w(\chi)=i_{Q'_w}^M\left({}^w r_{P_w}^L(\sigma\chi)\right). \tag{2}
$$
For generic $\chi$ this is a direct sum decomposition of the full module. Here is a proof in the general split case. Choose a standard supercuspidal support representative $(S,\tau)$ of $\sigma$ inside $L$. Each irreducible constituent of (2) has $M$-supercuspidal support represented by
$$
 {}^{wa}(S,\tau\cdot\chi|_S),\qquad a\in W_L,\quad {}^a S\subset H_w.
$$
Indeed $\sigma$ is a subquotient of supercuspidal induction. Apply exactness and the geometric lemma inside $L$. Every surviving term must take the full inducing Levi into $H_w$ since $\tau$ has zero proper Jacquet modules. Transitivity gives the indicated supports after induction to $M$.

If two layers $w,w'$ share a point of support, the representative pairs are conjugate by some $m\in W_M$. To use a Weyl representative, adjust any conjugating element by an element of the target Levi carrying its transported split maximal torus back to $T$. This inner adjustment preserves the isomorphism class. Thus
$$
 u=(w'a')^{-1}mwa\in N_W(S),\qquad
 {}^u(\tau\cdot\chi|_S)\simeq \tau\cdot\chi|_S .
$$
For each of the finitely many possible $u$ compare central characters on $A_S(F)$. For $x=\lambda(\varpi)$, $\lambda\in X_*(A_S)$, the ratio $\chi(u^{-1}xu)/\chi(x)$ must equal a fixed nonzero constant determined by $\tau$. A nonconstant ratio gives a proper algebraic exceptional set. If every such ratio is constant as a function of $\chi$, then for each $\beta\in X^*(L)$ use the characters $z^{v_F\circ\beta}$ to see that $u\beta-\beta$ vanishes on $A_S$. This difference belongs to $X^*(S)$ because $u$ normalizes $S$. Restriction to $A_S$ is injective on $X^*(S)$ since $A_S S_{\rm der}=S$ as algebraic groups. So $u$ fixes $X^*(L)$ pointwise in $X^*(T)$. The pointwise stabilizer is $W_L$, as one sees from a rational dominant character vanishing exactly on the simple coroots of $L$. It follows that $W_MwW_L=W_Mw'W_L$.

Away from the exceptional sets the layers therefore have disjoint supports. Choose a Bernstein center element whose scalars on the finite set of distinct points of support are pairwise distinct, using a generic linear combination of separating functions. On a finite length module the product of the corresponding linear factors, each raised to the length of the module, annihilates its action, by a composition series. Polynomial projectors for these relatively prime powers exist by the Chinese remainder theorem. Grouping the projectors by layer and applying them to the filtration gives the claimed splitting. The projected filtration has exactly one possibly nonzero quotient for each layer. Nothing here splits a nonsimple layer or discards its nilpotent action. In particular separation by elements of $A_M(F)$ alone is unnecessary.

## 2. Move the pairing to the inducing Levi

Take generic unitary $\chi$ satisfying all the hypotheses and the preceding separation. Consider a coefficient of (2) in the compact picture. Write $Q'_w=M_w N'$, $\delta'=\delta_{Q'_w}$, $E={}^w r_{P_w}^L(\sigma\chi)$ and $K_M$ for the compatible maximal compact of $M$. For smooth inducing sections $v$ and $v'$ of $E$ and $E^\vee$, use the usual smooth-dual identification for normalized induction. The coefficient is
$$
 c(m)=\int_{K_M}\langle v(km),v'(k)\rangle\,dk .
$$
The fixed shell $p_j=1_{d=j}p$ is compactly supported. In its pairing with $c$, substitute $km=n x k'$ with $n\in N'$, $x\in M_w$ and $k'\in K_M$. The Haar density in this order is $\delta'(x)^{-1}$ and the inducing section contributes $\delta'(x)^{1/2}$. Up to fixed measure constants the result is
$$
 \int_{K_M^2}\int_{d(x)=j}
 p_{k,k'}(x)\langle E(x)v(k'),v'(k)\rangle\,dx\,dk\,dk',
 \qquad
 p_{k,k'}(x)=\delta'(x)^{-1/2}\int_{N'}p(k^{-1}n x k')\,dn .
$$
Here $d$ kills the compact and unipotent variables. The outer integral is a finite sum independent of $j$, since $p$ has a common left and right compact level and the sections are locally constant on $K_M$. This is the compact-shell version of Hsu–Yao Lemma 4.9. The calculation needs no temperedness for $E$ and no convergence of an infinite series against $E$.

By (S), each $p_{k,k'}$ belongs to the Schwartz space for $R$ restricted to the dual of $M_w$. Transport by $w^{-1}$ identifies that representation with
$$
 ((\rho_L)_{H_w})_{b_w=0}
$$
on the dual of $H_w$. The distinguished representative sends positive roots of $L$ to positive roots of $G$, so $b_w$ is anti-dominant for $L$, $P_w$ is standard and $H_w$ is its face Levi. The weight cone is unchanged under restriction to $L$ and stable under $W$. Thus $b_w$ is nonnegative there and exposes the transported face. If $b$ was averaged over the face stabilizer, $b_w$ is invariant under the corresponding stabilizer in $W_L$ as well. The grading $d$ is unchanged. Apply (D) on $L$ to the transported test and actual Jacquet coefficient. Its inverse factor is precisely $D_\chi(t)$. Summing proves (1) for generic unitary $\chi$. This already suffices in the locality criterion by the ambient shell argument of §5.

## 3. Extension across singular twists and jets

For completeness we prove the stronger assertion made in the theorem. This avoids any assumption of regularity of the splitting projectors in §1.

Choose a small compact open $J$ of $G$ with Iwahori decomposition $J=J_U J_M J_{\bar U}$ for $P$, using intersections with the three groups. We can take principal congruence subgroups and shrink so $p$ is bi-$J_M$-invariant. Choose $a\in A_M(F)$ contracting $U$ and such that $a^{-1}$ contracts $\bar U$, with $aJ_Ua^{-1}\subset J_U$, $a^{-1}J_{\bar U}a\subset J_{\bar U}$. In the case $P=G$ take $a=1$. Write $X$ for the complex twist torus of $L$, $V_\chi=\Pi_\chi$, $B_\chi=(r_P V_\chi)^{J_M}$, and $W_0=V_\chi^J$ in the fixed compact picture. Let $q_\chi$ be the Jacquet projection. It is $M$-equivariant for the action $\delta_P^{-1/2}V_\chi$ on the source.

First $q_\chi(W_0)=B_\chi$. For $y\in B_\chi$ take a lift fixed by $J_M$ by averaging. For all sufficiently large $n$, its translate by $a^n$ is fixed by $J_{\bar U}$ as well. Averaging this vector by $J$ then agrees with averaging it by $J_U$, using the product decomposition with normalized Haar measures. Indeed $J_U$ acts transitively on $J/(J_MJ_{\bar U})$, so its Haar probability pushes forward to the same probability as Haar measure on $J$. Projection shows that the image of $W_0$ contains $(r_P V_\chi)(a)^n y$ for all sufficiently large $n$. The operator on $B_\chi$ is invertible and the space finite dimensional, so the span of such a tail contains $y$.

By exactness of compact invariants, (2) shows that $\dim B_\chi$ is constant on $X$. On each layer the twist is a character of the smaller Levi trivial on its compact subgroups, so the compact picture gives constant dimension even at reducibility points. Put $D=\dim W_0-\dim B_\chi$. Let $E_n(\chi)$ on $W_0$ be averaging by $a^{-n}J_Ua^n$. For fixed $n$ this is a regular matrix with values in a fixed finite dimensional compact-picture space. Indeed the integral is a finite sum of translates since the vectors are $J$-fixed. All translates are fixed by a common compact open subgroup and their compact-picture entries are regular in $\chi$ by Iwasawa decomposition. Since these compact subgroups exhaust $U$ increasingly,
$$
 \ker(q_\chi|_{W_0})=\bigcup_{n\ge0}\ker E_n(\chi).
$$
In one direction averaging preserves the coinvariant class. In the other direction a finite sum of differences by elements of $U$ dies under a sufficiently large average. The algebraic closed sets $\{\chi:\dim\ker E_n(\chi)\ge D\}$ cover $X$. One has nonempty interior by Baire and hence is all of $X$. For that $n$ the kernel has dimension exactly $D$ everywhere. Thus $B_\chi$ is the fiber of a regular vector bundle $B$ on $X$, obtained from the trivial space $W_0$ by quotienting by the kernel of this constant-rank matrix. In a nonvanishing minor chart the identification is ordinary elimination.

For each shell set $T_j(\chi)=(r_P V_\chi)(p_j)$ acting on $B_\chi$. These are regular endomorphisms of $B$. To verify this, use $\widetilde V_\chi=\delta_P^{-1/2}V_\chi|_M$ and write $A_\chi=(r_P V_\chi)(a)$ on $B_\chi$. The matrix $e_J\widetilde V_\chi(a)$ on $W_0$ descends to $A_\chi$, where $e_J$ denotes normalized averaging on $J$. This follows from the same $J_U$ averaging argument. Thus $A$ and its fiberwise inverse are regular. For fixed $j$ choose $N$ so that $\widetilde V_\chi(a^Nm)W_0$ is fixed by $J_{\bar U}$ for every $m$ in the compact support of $p_j$, uniformly in $\chi$. This follows from contraction and compactness, since $m^{-1}a^{-N}J_{\bar U}a^Nm\subset J$ for large $N$. After integrating against $p_j$, the vectors are also $J_M$-fixed. Hence
$$
 e_J\widetilde V_\chi(a)^N\widetilde V_\chi(p_j)|_{W_0}
 \quad\text{descends to}\quad A_\chi^N T_j(\chi).
$$
The matrix upstairs is regular by compactness. Descending in the minor charts and applying $A^{-N}$ proves the claim.

Now each coefficient of $D_\chi(t)\sum_j T_j(\chi)t^j$ is a regular section of $\operatorname{End}(B)$. At generic unitary $\chi$ the product has a finite upper bound on its powers by §2 applied to a basis and a dual basis of $B_\chi$. The functionals extend smoothly by projection to $J_M$-invariants. The countably many closed conditions that all coefficients above a given exponent vanish cover the generic unitary locus. Baire gives a nonempty relatively open set for one exponent. Such a set is Zariski dense in $X$, so every one of those higher coefficients is zero identically. The lower bound follows from the support of $p$. Since each $p_j$ is bi-$J_M$-invariant, the resulting identity proves (1) for every smooth coefficient. Reduction of this regular endomorphism identity modulo any power of the maximal ideal of a point gives the corresponding identity on jets of the bundle. Derivatives here apply to the entire normalized expression, including $D_\chi(t)$.

These jets agree with genuine Jacquet modules. Let $C$ be a finite dimensional local complex algebra obtained by quotienting the local ring of $X$ at $\chi$ by a power of its maximal ideal. Induce over $C$ using the tautological twist modulo that power. Its compact picture restricts on $J$-fixed vectors to $W_0\otimes C$. As a smooth complex representation it has a finite filtration with $\dim_{\mathbb C} C$ successive quotients $V_\chi$, using a composition series of $C$ as a module over itself. Exactness shows that the dimension of the $J_M$-fixed Jacquet space is $(\dim_{\mathbb C} C)\dim B_\chi$, and the lifting argument gives a surjection from $W_0\otimes C$. Its kernel contains the kernel of $E_n$ over $C$ by averaging. The latter has dimension $(\dim_{\mathbb C} C)D$ by the constant-rank minor calculation. Hence these kernels agree. The compact averages computing $A$ and $T_j$ work over $C$ with the same finite sums, proving the identification including their actions.

This argument controls the degeneration of induced families. It gives no automatic bound for nonsplit extensions already present inside $r_{P_w}^L\sigma$ at the discrete stage. In particular an argument replacing that module by its semisimplification would leave (D) unproved.

## 4. A finite sufficient test at a discrete series

The same argument gives a sufficient test on **some** nonsplit discrete Jacquet modules. The order of operations matters. Collect the weight spaces belonging to colliding layers before specializing the unramified character. A weight space shared by several layers is counted just once.

Fix a discrete $\sigma$ of $G$ with supercuspidal support $(S,\tau)$, so that $\sigma$ is a subquotient of $i_{Q_S}^G\tau$. We use standard $Q_S$ and take $\tau$ possibly nonunitary, writing it as a unitary supercuspidal times an unramified twist. Denote by $x$ a further unramified twist of $S$ and by $V_x=i_{Q_S}^G(\tau x)$ the family. For $r_P V_x$ keep only the indices $w$ for which $\,{}^w S\subset M$. Group these indices into classes $C$ according to equality of the $M$-conjugacy class of $\,{}^w(S,\tau)$ at $x=1$. Thus the entire layer indexed by $w$ at $1$ has a single point of supercuspidal support in $M$. In $\rho_S$ put
$$
 U_C=\sum_{w\in C}(\rho_S)_{w^{-1}b=0},\qquad
 Z_C(x,t)=L(0,\tau x\nu_t,U_C)^{-1}. \tag{3}
$$
Every $w^{-1}b$ is central on the dual Levi of $S$. The sum is the internal sum of the corresponding subspaces, equivalently the direct sum of the weight spaces for the connected dual center occurring at least once. In particular each summand in the displayed sum is a direct summand of $U_C$ as a dual Levi representation with its commuting Weil action.

**Proposition.** For a coefficient of the generalized Bernstein support summand $C$ of $r_P^G\sigma$, the polynomial $Z_C(1,t)$ clears every pairing in (D). Consequently (D) holds if
$$
 Z_C(1,t)\mid L(0,\sigma\nu_t,\rho)^{-1} \tag{4}
$$
for each class $C$ present in $r_P^G\sigma$. This is a sufficient condition, potentially stronger than necessary.

**Proof.** Fix a level $J_M$ as in §3. Choose a Bernstein center element $z$ of $M$ separating the finitely many support points at $1$. Write $f_w(x)$ for its regular value on $\,{}^w(S,\tau x)$ and let $h$ be one plus the constant dimension of the entire $J_M$-fixed Jacquet module. Form
$$
 A_C(x)=\prod_{w\notin C}(z-f_w(x))^h .
$$
This is a regular endomorphism on the Jacquet bundle of §3. Indeed on $J_M$-fixed vectors $z$ is represented by the fixed compact Hecke element $ze_{J_M}$, obtained by applying the central natural transformation to the averaging idempotent in the left regular representation on compactly supported smooth functions. The regularity calculation of §3 applies to that Hecke element as well. For generic $x$, the splitting of §1 shows that $A_C(x)$ kills the fixed vectors of every layer outside $C$. Each such layer has just one generalized eigenvalue for $z$, so the dimension bound suffices.

For $w\in C$, the compact-shell formula of §2 and (S2) on $\,{}^wS$ show that the layer pairing is cleared by $L(0,\tau x\nu_t,(\rho_S)_{w^{-1}b=0})^{-1}$. Here the shell form of (S2) works at nonunitary $\tau x$ by coefficientwise continuation. This polynomial divides $Z_C(x,t)$ by (3). Consequently the regular series
$$
 Z_C(x,t) A_C(x)\sum_j T_j(x)t^j
$$
has finite upper degree for generic $x$. By the same Baire argument it is Laurent polynomial over the whole twist torus. At $1$ the operator $A_C(1)$ is invertible on the generalized summand $C$ and commutes with the $T_j(1)$. Restrict and apply its inverse. This proves the polynomial bound there, even when individual layers have merged. By exactness, $r_P\sigma$ is a subquotient of $r_P V_1$. Passing to the generalized support summand and then compact invariants is exact, so the bound descends, as required.

### Checking (4) by Frobenius multiplicities

Use geometric Frobenius of norm $q^{-1}$. Let $E$ be the inertia invariants in the Weil–Deligne space for $\tau$ composed with $\rho_S$, with Frobenius $F$ and monodromy $N$. Put
$$
 m(\alpha)=\dim E_{F=\alpha},\qquad
 k_C(\alpha)=\dim\big((U_C^{I_F})_{F=\alpha}\cap\ker N\big),
$$
where $U_C$ has the action through the same parameter. Suppose the parameter for $\sigma$ is tempered and the gamma factors of $\sigma$ and $\tau$ for this $\rho$ agree as functions along the grading twist. The latter follows from Hsu–Yao (LLC7) and Lemma 4.15 applied to unitary grading twists, using rational continuation and the degree-one assumption. Alternatively it suffices that the ambient and inducing Weil–Deligne parameters have matching semisimple inertia-invariant Frobenius multiplicities after composition with $\rho$.

Under either input (4) is equivalent to the finite list
$$
 k_C(\alpha)\le \max\{0,m(\alpha)-m(\alpha/q)\}
 \quad\text{for each eigenvalue }\alpha\text{ of }F. \tag{5}
$$
Indeed at $t=\alpha^{-1}$ the order of the Artin gamma factor with grading twist $t$ at $s=0$ is
$$
 \dim\ker(N:E_\alpha\to E_{\alpha/q})
 -
 \dim\operatorname{coker}(N:E_\alpha\to E_{\alpha/q})
 =m(\alpha)-m(\alpha/q).
$$
The dual kernel appearing at $q^{-1}t^{-1}$ is dual to that cokernel, by $FNF^{-1}=q^{-1}N$ and exactness of inertia invariants for finite inertia image. The epsilon monomial has no zero or pole on the torus. Thus the difference on the right agrees with that for the ambient parameter. By temperedness the ambient inverse factor has all its roots in $|t|\ge1$ and the dual inverse factor evaluated at $q^{-1}t^{-1}$ has all its roots in $|t|\le q^{-1}$. So the numerator multiplicity is the positive part of that difference. This proves the equivalence.

For example (5) is automatic for a class if its selected inertia-invariant kernel eigenvalues $\alpha$ have $m(\alpha/q)=0$. More generally it compares the whole collection of transported faces at a colliding support point with the **difference** of adjacent Frobenius multiplicities. It imposes no semisimplicity requirement on the Jacquet action at that point. For large faces the test can overestimate the required polynomial, since (3) uses only supercuspidal induction on the face Levi and omits its additional discrete-series constraints.

## 5. Application to every face for the three-dimensional Iwahori example

We apply the criterion to the split $G_2$ discrete series constructed in G2.md, with the complete Borel Jacquet computation in G2regular.md §2. Under the parameter inputs below the comparison holds for this **one discrete series and all algebraic highest weights on every face**, including both maximal proper Levi subgroups. No geometric standard-module comparison is needed in this calculation.

Use $G=G_0\times\mathbb G_m$ with $G_0$ split of type $G_2$, the grading by the second coordinate and $\Pi=\pi\boxtimes\chi$ as in those notes, $u=\chi(\varpi)$ unitary unramified. Write $a,c$ for the long and short simple roots of the dual $G_2$ and $s_a,s_c$ for their reflections. The two characters of $r_B\Pi$ are
$$
 \tau_1(a,c)=(q^{-1},1),\qquad
 \tau_2(a,c)=(q,q^{-1})=s_a\tau_1(a,c),
$$
with common central value $u$ and trivial compact-unit action. Their generalized dimensions are two and one respectively. Here $\tau_i(a,c)$ abbreviates the two values at the cocharacters evaluated on $\varpi$. We use that $\Pi$ is a subquotient of $i_B^G\tau_1$. The stabilizer of $\tau_1$ in $W$ is $\langle s_c\rangle$, by the real dominant chamber and the single vanishing simple value of its logarithm.

Take any graded representation
$$
 \rho=\widehat z\otimes\bigoplus_{\lambda}V_\lambda\otimes B_\lambda
$$
with $\widehat z$ the central degree-one weight and $B_\lambda$ multiplicity spaces with trivial or commuting bounded Weil action. Use (S) and the torus parameter normalization. Assume either the semisimple parameter compatibility in G2regular.md §4, or the tempered and grading gamma compatibility of §4 above. For the Levi with root $c$ use the usual parameter of a twisted rank-one Steinberg representation. These are the local factor inputs to the calculation.

Write $\lambda=ma+nc$ with simple coroot pairings
$$
 r=2m-n\ge0,\qquad h=2n-3m\ge0 .
$$
On $V_\lambda$ let $d_k$ be the weight multiplicity summed over weights whose $a$-coordinate is $k$. We need only the first $r+1$ coefficients, where $d_{m+1}=0$. The Weyl formula gives
$$
 d_{m-j}-d_{m-j+1}
  =(h+1)[X^j](1-X)^{-3}(1-X^2)^{-1},
 \qquad 0\le j\le r. \tag{6}
$$
Indeed in the character formula factor out the highest monomial and use $X=e^{-a},Y=e^{-c}$. The numerator terms from $1,s_c$ sum to $1-Y^{h+1}$. For every other element the difference of the shifted highest weight and its translate has $a$-coordinate at least $r+1$. To see this, telescope along a reduced word by adding reflections on the right. All added increments are nonnegative combinations of simple roots, and at the first $s_a$ the increment is $(r+1)a$ or $(r+1)s_c a$, with the same $a$-coordinate. Hence through degree $r$ only the first two terms contribute. Divide first by the denominator factor $1-Y$ and set $Y=1$. The other positive roots $a,a+c,a+2c,a+3c,2a+3c$ give $(1-X)^4(1-X^2)$. Taking the first difference proves (6).

Each eigenvalue $\zeta$ on $B_\lambda^{I_F}$ contributes phase $u\zeta$ at all heights, with $|u\zeta|=1$. The ambient inverse factor contains at least $d_k-d_{k+1}$ copies of $1-tu\zeta q^{-k}$ for the heights in (6), with contributions summed over multiplicities. For the semisimple hypothesis this follows from the bound on the kernel of $N:E_k\to E_{k+1}$, applied separately to the invariant summands $V_\lambda$ with each phase. For the gamma hypothesis use the difference formula of §4. Other highest weights with the same phase contribute nonnegative differences at $k\ge0$, since $d_k\ge d_{k+1}$ there. For the last inequality put $\theta=2a+3c$, so $\langle a,\theta^\vee\rangle=1$, $\langle c,\theta^\vee\rangle=0$. There is an $\mathfrak{sl}_2$ triple with semisimple element $2\theta^\vee$. Take the orthogonal roots $a$ and $a+2c$, whose sum and difference are not roots. Their coroots add to $2\theta^\vee$, since $(a+2c)^\vee=3a^\vee+2c^\vee$ and $\theta^\vee=2a^\vee+c^\vee$. Adding the two commuting root triples therefore gives the desired triple. Its weights on $V_\lambda$ are $2k$, so each irreducible string proves the inequality. Thus it suffices to check the required copies separately in each selected highest-weight summand. Note $m-r=n-m=r+h\ge0$.

For anti-dominant $b$ a summand contributes to the face only when its highest weight has degree zero there. Then the face subspace is the highest line for $M=T$, or the full highest simple-root string for a rank-one Levi, by the highest-weight description and strict negativity off the Levi.

**Torus.** The class of $\tau_1$ selects from (3) the weights $\lambda,s_c\lambda$ at height $m$. There are at most $h+1$ distinct lines, since for $h=0$ these weights agree. The class of $\tau_2$ selects $s_a\lambda,s_c s_a\lambda$ at height $m-r$. For $r=0$ the previous bound applies. For $r>0$ the right side of (6) at $j=r$ is at least three. Thus (4) holds for both classes.

**Levi with root $a$.** Here $\tau_1$ and $\tau_2$ are $W_M$-conjugate, so there is a single class on the actual Jacquet module. Indeed every simple constituent has a nonzero torus Jacquet module, by its principal-series support and the rank-one case of supercuspidal support, and the torus characters are accounted for by transitivity. Its transported face spaces in (3) are the $a$-string $\lambda-ja$, $0\le j\le r$, and its $s_c$-translate, since the indices are $W_M\backslash W_M\langle s_c\rangle$. The two lines at $j=0$ satisfy the same bound as above. For $1\le j\le r$ there are at most two weight lines at height $m-j$, whereas (6) supplies at least three. This proves (4), including the possible nonsplit action across the two torus exponents.

**Levi with root $c$.** There are now two distinct support classes. For $\tau_1$ the only relevant coset is $W_M$ itself. The $c$-string contributes $h+1$ lines at height $m$, exactly the multiplicity in (6).

For the other class use the actual rank-one representation. By transitivity its Borel Jacquet module consists of $\tau_2$ with multiplicity one. Every constituent has nonzero Borel Jacquet module for the same rank-one reason as above, so exactness forces irreducibility. The semisimple rank-one factor is of $\mathrm{GL}_2$ type, as seen by the cocharacter basis $a+2c,a+c$ with difference $c$ and simple root pairings $1,-1$. The central multiplicative factor is separate. Normalized Frobenius reciprocity embeds this constituent in the principal series for $\tau_2$. Since $\tau_2(c)=q^{-1}$, it is the unique irreducible subrepresentation, an unramified twist of Steinberg in the descending induction convention. Its usual Weil–Deligne Frobenius has the indicated values $\tau_2$, and its monodromy raises along $c$. On the highest $c$-string the kernel therefore consists of the highest line only. Its inverse factor on that string contributes just $1-tu\zeta q^{-(n-m)}$, cleared by (6) at $j=r$. The shell identity (S2) for the twisted discrete series on the Levi proves the required pairing. The case $M=G$ follows by direct sum as before.

This proves (D) in the stated example for every face, with the above external inputs. It does not classify the other discrete series of $G_2$.
