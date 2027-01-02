# The discrete pairing for maximal support Levis and regular toral data

**Model ID** GPT-6 (exact ID unavailable)

Here is one case of the discrete-series pairing (D) across Bernstein components, without a model for the block. We use the anti-dominant exposing character convention of §5 of the article and the split setting. The normalized Jacquet module is taken for the standard parabolic $P=MU$. Let $R=(\rho_M)_{b=0}$ with $M$ the full Levi of $b$. Use the compact-shell and spectral assumptions of that section, actual Weil–Deligne factors, temperedness for unitary discrete series, unramified twist compatibility, and compatibility under conjugation. The Weil action on $\rho$ can be bounded and nontrivial. We do not use universal contragredient compatibility.

**Proposition.** Let $\pi$ be unitary discrete modulo center and suppose a representative $(S,\kappa)$ of its supercuspidal support has
$$
 \dim A_S-\dim A_G\le 1 ,
$$
where $A_S$ denotes the connected split center. Assume Hsu–Yao's (LLC7) for $\rho$ for this support and its unitary unramified $G$-twists, or just the multiplicity equality (5) below. For every $b$ as above the discrete pairing holds. In fact for $P$ proper the actual Jacquet module is either zero or a single essentially supercuspidal representation $\tau$ and
$$
 D(\tau,R;t)\mid D(\pi,\rho;t),\qquad
 D(\pi,\rho;t)=L(0,\pi\nu_t,\rho)^{-1}.
 \tag{1}
$$
Here $\nu_t(g)=t^{v_F(\nu(g))}$. No restriction on ramification or monodromy of the supercuspidal datum is needed. Applied on inducing Levis, the proposition and the reduction to discrete pairings treat any induced test whose inducing discrete series has the displayed support bound in its own Levi. The fixed-test descent of Theorem 5.5 still requires (S), (A) and (Q) at the face stages.

## 1. The actual module

For $M=G$ use (S2) and divisibility for a direct summand. For $M$ proper and $S=G$ the Jacquet module vanishes. Otherwise $S$ is maximal proper. Embed $\pi$ in normalized supercuspidal induction from a parabolic with Levi in the indicated support class. Use exactness and the filtration version of the geometric lemma. A surviving layer requires $w S w^{-1}\subset M$, hence equality since $M$ is proper. Thus $M$ is maximal proper as well. Each surviving layer is a single conjugate of $\kappa$. We use the supercuspidal support and subrepresentation theorems and the geometric lemma as in Hsu–Yao §5.2.

Having identified one conjugate with $M$, the possible double cosets are indexed by $N_W(M)/W_M$. This acts faithfully on the one-dimensional orthogonal complement to $X^*(G)_{\mathbb R}$ in $X^*(M)_{\mathbb R}$ because the pointwise stabilizer of $X^*(M)_{\mathbb R}$ is $W_M$. It acts by isometries, so there are at most two layers, and if there are two their real exponents are opposite. Indeed the real central character on $A_G$ is zero by unitarity. Casselman's strict criterion (Hsu–Yao Theorem 5.7) allows just the open positive ray on the complement. At most one layer can therefore contribute to $r_P\pi$, counted with multiplicity. This proves the assertion about the module, including possible singular support.

In the nonzero case write $\tau=\tau_0|\cdot|^\lambda$, with $\tau_0$ unitary supercuspidal and $\lambda\in X^*(M)_{\mathbb R}$ its real exponent in the convention $|\cdot|^\lambda(\mu(\varpi))=q^{-\langle\lambda,\mu\rangle}$. Frobenius reciprocity gives $\pi\hookrightarrow i_P^G\tau$. Strict positivity and anti-dominance yield
$$
 \lambda=c-k b,\qquad c\in X^*(G)_{\mathbb R},\quad k>0 .
 \tag{2}
$$
Indeed the two noncentral classes $\lambda,-b$ have positive pairing with the unique omitted simple coroot. For the simple root projected to $X^*(M)_{\mathbb R}$ this sign follows by orthogonal projection along the span of the simple roots of $M$ using a Weyl-invariant inner product.

## 2. Counting zeros without identifying monodromies

For a parameter composed with the indicated representation, let $r$ be the Weil representation of the resulting Weil–Deligne pair, including the diagonal shift from $\mathrm{SL}_2$. Decompose by characters $\omega$ of the connected center $Z(\widehat G)^\circ$. This decomposition is common to $\rho$ and $\rho_M$. Write $m_\omega(a)$ for the multiplicity of the geometric Frobenius eigenvalue $a$ on the inertia invariants of $r$ on this component. Use superscripts $G$ and $M$ for the data $(\pi,\rho)$ and $(\tau,\rho_M)$.

The rational identities used are equality of
$$
 \gamma(s,\pi\chi,\rho,\psi)
 =
 \gamma(s,\tau\chi|_M,\rho_M,\psi)
 \tag{3}
$$
for unitary unramified $G$-twists $\chi$. Hypothesis (LLC7) for those embeddings gives (3) by twisting further by $|\nu|^{iy}$, $y\in\mathbb R$, using the common degree-one grading and rational continuation in $q^{-s}$. At the points used for continuation avoid the finitely many zeros and poles of the individual factors. Alternatively equality of the semisimple infinitesimal Weil parameters in $\widehat G$ already gives the multiplicity equality below directly.

For each component the order of the gamma factor at $q^{-s}=a^{-1}$ is
$$
 m_\omega(a)-m_\omega(a/q).
 \tag{4}
$$
Indeed a Frobenius string $a_0,q a_0,\ldots,q^{n-1}a_0$ has kernel eigenvalue $a_0$ for the raising operator, and dual kernel eigenvalue $(q^{n-1}a_0)^{-1}$. It contributes a zero at $a_0^{-1}$ and a pole at $(q^n a_0)^{-1}$, exactly (4). Epsilon monomials are units there. This uses duality of the Weil–Deligne representation in the definition of gamma, with no assertion about the parameter of the contragredient group representation.

To separate the components in (3), choose a generic unitary unramified $\chi$ of $G$. It multiplies all eigenvalues of component $\omega$ on both sides by the same unit scalar $\omega(\widehat\chi)$. For two distinct $\omega$ the ratio varies nontrivially, by the split central cocharacter identification in Hsu–Yao (2.9.1). Thus the finitely many possible locations of zeros and poles from different components are disjoint generically. Comparing orders and undoing the scalar gives (4) equal on the two sides separately on each $\omega$. Iterating toward $a/q^j$ and using finite support gives
$$
 m^G_\omega(a)=m^M_\omega(a) \quad(a\ne 0).
 \tag{5}
$$

## 3. The top shift on a component

On a fixed component $\omega$ decompose $\rho_M$ by $b$-degrees $i\ge0$. By (2) the real shift on that subspace is $u_i=\langle c,\omega\rangle-ki$. Here $\langle c,\omega\rangle$ is the common value of $c$ on its weights. In particular $u_i\le u_0$. On inertia invariants every Frobenius string from degree $i$ has the shape
$$
 a_0,qa_0,\ldots,q^{n-1}a_0,
 \qquad |a_0|=q^{-u_i-(n-1)/2}.
$$
This follows by decomposing the tempered parameter of $\tau_0$ composed with $\rho_M$ into bounded Weil factors tensored with irreducibles of $\mathrm{SL}_2$. Taking inertia invariants preserves the strings. A negative contribution to (4) from this string can occur only at $a=q^n a_0$, of modulus $q^{-u_i+(n+1)/2}>q^{-u_0}$.

Let $a$ be a kernel eigenvalue on the face, so $|a|\le q^{-u_0}$. The contribution of every string to (4) on the $M$ side is nonnegative at that $a$, and every face string with this kernel eigenvalue contributes one. By (5), the same difference on the $G$ side is at least the entire face multiplicity. Each string there contributes at most its kernel multiplicity. Hence the $G$ kernel has the required multiplicity at $a$. Multiplying over $a$ and $\omega$ proves (1). The shell form of (S2) for $\tau_0$ at the complex unramified shift $\lambda$ now proves (D).

The counting argument itself only needs the top-shift inequality on every connected central component. It applies to other individual essentially tempered inducing data with (5) and that inequality. In higher relative rank, positivity in Casselman's cone does not by itself imply (2), and the argument in §1 does not remove extensions.

## 4. A higher-rank criterion using the infinitesimal parameter

Here is a different sufficient criterion, allowing shifts which do not have the form (2). Use the stronger input that the infinitesimal Weil parameters themselves, with the diagonal $\mathrm{SL}_2$ shift included, are conjugate in $\widehat G$. Let $L\subset M$ be a Levi, $\eta$ a unitary discrete datum on $L$, and $\lambda\in X^*(L)_{\mathbb R}$. Suppose $\pi$ has tempered parameter and its infinitesimal Weil parameter equals that of $\eta|\cdot|^\lambda$ after inclusion and conjugation. Write $e$ for the raising nilpotent of this inducing datum. Use $\mathfrak g,\mathfrak m,\mathfrak u,\overline{\mathfrak u}$ for the complex dual Lie algebras, with $\mathfrak u$ the positive radical. In any stable space $\mathfrak v$ let $\mathfrak v_j$ denote the subspace fixed by inertia on which geometric Frobenius in the common Weil parameter acts by $q^{-j}$.

Suppose
$$
 [e,\mathfrak m_0]=\mathfrak m_1,\qquad
 [e,\overline{\mathfrak u}_0]=\overline{\mathfrak u}_1.
 \tag{6}
$$
Then
$$
 D(\eta|\cdot|^\lambda,R|_{\widehat L};t)
 \mid D(\pi,\rho;t).
 \tag{7}
$$
In particular (6) is automatic if $L=M$ and $\lambda$ is weakly dominant for $P$. This allows essentially tempered data on the face Levi in any relative rank and with arbitrary monodromy. For smaller $L$ condition (6) can also be checked by a finite calculation on the adjoint Weil–Deligne parameter.

**Proof.** Let $C$ be the identity component of the centralizer of the common infinitesimal Weil image in $\widehat G$, with Lie algebra $\mathfrak g_0$. Write $N$ for the raising nilpotent of $\pi$. Temperedness gives
$$
 [N,\mathfrak g_0]=\mathfrak g_1 .
$$
Indeed on the inertia invariants of the adjoint representation the bounded Weil factor commutes with the triple. In each irreducible $\mathrm{SL}_2$ string the step with Frobenius eigenvalue $q^{-1}$ has a predecessor with eigenvalue $1$, because the center of the absolute values of the string is $1$. Thus $C N$ contains a nonempty Zariski open subset of the vector space $\mathfrak g_1$ by surjectivity of the differential and constructibility. Under (6) the morphism
$$
 C\times\mathfrak u_1\longrightarrow\mathfrak g_1,\qquad
 (g,x)\longmapsto\operatorname{Ad}(g)(e+x)
$$
also has surjective differential at $(1,0)$, since its image on tangent spaces is $[\mathfrak g_0,e]+\mathfrak u_1$. The two images must intersect. After conjugating by $C$, one can therefore write $N=e+x$ with $x\in\mathfrak u_1$, leaving the infinitesimal Weil representation unchanged. Every positive dual root outside $M$ has strictly negative $b$-degree. Since all $b$-degrees are nonnegative on $\rho$, $d\rho(x)$ kills $R$. The inertia-fixed kernel of $dR(e)$ thus embeds Frobenius-equivariantly in the inertia-fixed kernel of $d\rho(N)$, proving (7).

For $L=M$ the central shift does not change the action on $\mathfrak m$, so the first surjectivity follows by the same string argument for $\eta$. On $\overline{\mathfrak u}$ every central weight has real shift $u\le0$ by weak dominance. The absolute values in its strings are centered at $q^{-u}\ge1$. Again a step with eigenvalue $q^{-1}$ has a predecessor with eigenvalue $1$. This proves the second surjectivity.

If every Jacquet coefficient is a sum of coefficients of subquotients of inductions of data satisfying (6) with this infinitesimal parameter, (7) gives (D) by the shell test. This last coefficient assertion is an additional requirement. Condition (6) alone gives no control of arbitrary nonsplit extensions.

## 5. Regular toral support, including ramified characters

A second case of (D) allows arbitrarily large relative rank. Suppose $\pi$ is unitary discrete modulo center with supercuspidal support $(T,\theta)$ and **trivial Weyl stabilizer of the full smooth character $\theta$**. Require neither unramifiedness nor regularity of the real part alone. Use the following external inputs.

* Use the Bernstein center theorem separating distinct supercuspidal supports inside an inertial class, the usual exactness, adjunction, support and geometric lemma inputs, and Casselman's criterion.
* Use the split semisimple rank-one principal series irreducibility test. In the precise direction needed, for a simple root $\alpha$ and a torus character $\xi$ with $s_\alpha\xi\ne\xi$, the normalized induction to the rank-one Levi is irreducible if $\xi\circ\alpha^\vee\ne|\cdot|^{\pm1}$. This is the rank-one input in the regular principal series criterion of Rodier, *Décomposition de la série principale des groupes réductifs $p$-adiques*.
* Use torus factors and (5) between a unitary discrete series and its toral support, on $G$ for $\rho$ and on the Levis below for the restriction of $R$. As proved in §2, (LLC7) for these data suffices. For the ambient group equality of total inertia-invariant multiplicities suffices. On the inducing Levi use the separate central components.

**Theorem.** Under these inputs every smooth coefficient of $r_P\pi$ is a sum of coefficients of subrepresentations of normalized inductions to $M$ from essentially discrete series on Levis $L\subset M$ satisfying (7). Thus (D) holds. The result covers singular real exponents provided no Weyl element other than the identity fixes the full character.

### 5.1. The active roots

Write $\theta=\theta_u|\cdot|^\lambda$ with $\theta_u$ unitary. By unitarity of the central character $\lambda$ lies in the real root span. Put
$$
 A=A_\theta=\{\alpha\in\Phi(G,T):\theta\circ\alpha^\vee=|\cdot|\}.
$$
This uses both signs of roots. For distinct $\alpha,\beta\in A$ the difference $\alpha^\vee-\beta^\vee$ cannot be a coroot, since the character would be trivial on it and a reflection would fix $\theta$. By the root-string property their inner product is nonpositive. Thus also $(\alpha,\beta)\le0$ in a Weyl-invariant Euclidean metric. The roots in $A$ are linearly independent. Indeed a dependence, separated into positive and negative parts, would equate two sums on disjoint supports. Their inner product is nonpositive, so both sums would be zero. A nonempty positive sum cannot vanish since $(\lambda,\alpha)>0$ for each $\alpha\in A$.

We record a consequence for any subset $B\subset A$. The orthogonal projection $\lambda_B$ of $\lambda$ onto its span is a strictly positive linear combination of all roots of $B$. If a negative part $y$ occurred, writing $\lambda_B=x-y$ with $x,y$ nonnegative on disjoint supports would give $(\lambda,y)=(x,y)-(y,y)<0$. A missing coefficient at $\alpha$ would give $(\lambda,\alpha)\le0$. Both are impossible.

### 5.2. Chambers force the orientation

For each $w\theta$ in the Borel Jacquet module of $\pi$ consider the chamber $w^{-1}\mathcal C$ in the semisimple real cocharacter space, where $\mathcal C$ is the open dominant chamber. Each Borel character occurs at most once by the geometric lemma for the principal series and regularity. Across any wall other than a hyperplane of $A$, the adjacent character also occurs. Indeed for a simple root $\alpha$ the rank-one Levi Jacquet module has an irreducible constituent whose Borel Jacquet contains $w\theta$, by exactness and transitivity. That constituent embeds by adjunction into the rank-one induction of $w\theta$, which is irreducible across this wall. Its Borel Jacquet also contains $s_\alpha w\theta$.

Consequently every chamber having the same signs on $A$ as $w^{-1}\mathcal C$ occurs. One can join two interior points inside this open convex sign region and perturb the path to cross the other walls one at a time. Its closure
$$
 K=\{x:\epsilon_\alpha\alpha(x)\ge0\quad(\alpha\in A)\}
$$
is the union of the corresponding closed chambers, with signs $\epsilon_\alpha$ dictated by the first chamber. Casselman's strict criterion gives $\lambda(x)>0$ on every nonzero $x\in K$, since $w'\lambda$ is a strictly positive linear combination of all simple roots for each of the occurring $w'\theta$. Such a character exists by the supercuspidal support theorem. The cone $K$ can contain no line, so $A$ spans the full root space and is a basis. Evaluating on the dual basis to the signed roots shows that $\lambda$ is a strictly positive combination of the $\epsilon_\alpha\alpha$. By §5.1 all signs are positive. In particular
$$
 w A_\theta\subset\Phi^+\qquad\text{whenever }w\theta\text{ occurs in }r_B\pi .
 \tag{8}
$$
Here and below the Borel itself is also denoted $B$ when used in a Jacquet subscript.

### 5.3. The Jacquet module and an essentially discrete inducing datum

Group the constituents of $r_P\pi$ by their actual $M$-supercuspidal supports. The Bernstein center splits the module into these summands by polynomial projectors on the finite set of generalized central characters. Each irreducible constituent has nonzero Borel Jacquet module, since by the geometric lemma its support is toral and by the subrepresentation theorem it embeds in a principal series. All characters in its Borel Jacquet belong to the same $W_M$-orbit.

In one support summand choose an occurring character $\xi=w\theta$ and set $A'=A_\xi$, $A_M'=A'\cap\Phi(M,T)$. By (8) these roots are positive. For any other character $v\xi$ of this summand, $v\in W_M$, the roots $v A_M'$ are positive as well. The chamber argument of §5.2 inside $M$ shows that every irreducible constituent with character $\xi$ already has every such $v\xi$ in its Borel Jacquet. Indeed the two chambers have the same signs on all roots of $A_M'$, and each required crossing is irreducible in rank one. As $r_B\pi$ is multiplicity free, there is room for only one constituent in this support summand, counted with multiplicity. Hence the summand itself is irreducible. Denote it by $J$.

After replacing $\xi$ by a further $W_M$-conjugate with the same orientation, we may suppose $A_M'$ spans the root space of a standard Levi $L\subset M$ and is contained in $\Phi^+(L,T)$. To see this, choose a real cocharacter $x$ vanishing on $A_M'$ and on no root of $M$ outside its span. Choose a chamber of $M$ whose closure contains $x$ and on which $A_M'$ is positive, by perturbing $x$ slightly in a strictly dominant direction. Move this chamber to the dominant one by $W_M$. The roots vanishing on the transported $x$ form the desired standard Levi root system. The conjugated character occurs in $J$ by the same chamber argument. All positive roots outside $M$ stay positive. From now on use $\xi,A',A_M'$ for this choice and $\lambda'$ for its real exponent.

Take an irreducible quotient $\tau$ of the Jacquet module of $J$ for this Levi inside $M$ having $L$-support $(T,\xi)$. This support occurs by transitivity. One can first project to that generalized central character to obtain the quotient. Adjunction gives $J\hookrightarrow i_L^M\tau$ for the indicated standard parabolic. Let $\lambda_L$ be the orthogonal projection of $\lambda'$ to the root span of $L$ and put $\delta=\lambda'-\lambda_L\in X^*(L)_{\mathbb R}$. Then
$$
 \tau_0=\tau|\cdot|^{-\delta}
$$
is unitary discrete modulo center. In detail, its central character is unitary, and each Borel exponent has real part $v\lambda_L$ for some $v\in W_L$ with $v A_M'$ positive, by exactness, transitivity and (8). The vector $\lambda_L$ is a strictly positive combination of all members of $A_M'$ by §5.1. Their images under $v$ span the root space of $L$. Thus every simple root of $L$ has strictly positive coefficient in $v\lambda_L$. This implies the full Casselman criterion here. Every irreducible constituent of any standard Jacquet module of $\tau_0$ has toral support and hence a nonzero Borel Jacquet module. Its real central exponent is the projection of one of the preceding Borel exponents. In this projection the coefficients of the omitted simple roots remain strictly positive in the restricted simple basis.

### 5.4. Two explicit triples

In the complex dual Lie algebra choose root vectors $E_\alpha,F_\alpha$ for the dual roots $\alpha^\vee,-\alpha^\vee$ normalized by $[E_\alpha,F_\alpha]=\alpha$, for $\alpha\in A'$. Cross brackets $[E_\alpha,F_\beta]$ vanish for $\alpha\ne\beta$ by §5.1. Write $2\lambda'=\sum_{\alpha\in A'}c_\alpha\alpha$. Then
$$
 \left(\sum_{\alpha\in A'} E_\alpha,\quad 2\lambda',
              \quad \sum_{\alpha\in A'}c_\alpha F_\alpha\right)
$$
is an $\mathfrak{sl}_2$ triple since $\langle\lambda',\alpha^\vee\rangle=1$. Likewise use $A_M'$ and $2\lambda_L$ in $\widehat L$, with the newly computed coefficients. This includes the trivial homomorphism for an empty set. The two triples integrate to homomorphisms from $\mathrm{SL}_2(\mathbb C)$ by the standard integration theorem. The unitary torus parameter of $\xi_u$ centralizes both, because $\xi_u\circ\alpha^\vee=1$ for all $\alpha\in A'$.

Pairing that unitary Weil parameter with the first homomorphism gives a tempered model whose infinitesimal Weil representation is the torus parameter of $\xi$. The second gives a tempered model with infinitesimal Weil representation of $\xi|\cdot|^{-\delta}$. Twisting the latter model by $|\cdot|^\delta$ restores the common Weil representation. This uses geometric Frobenius with diagonal $\mathrm{diag}(q^{-1/2},q^{1/2})$ in $\mathrm{SL}_2$.

These models compute the required inverse factors without identifying the triples of an independently specified correspondence. For a tempered Weil–Deligne representation the multiplicity in the inertia-fixed kernel at $a$ is $m(a)-m(a/q)$ if $|a|\le1$, and zero otherwise, directly by the string calculation in §2. Thus (5) identifies the kernel multiplicities for $\pi$ and the first model after applying $\rho$. For $\tau_0$ and the second model apply (5) with $R|_{\widehat L}$ separately on the connected central components for $L$. This last separation is needed to preserve equality after twisting by $\delta$, which is central for $L$.

Finally the difference of the raising operators is the sum over $A'\setminus A_M'$. Every one of these dual roots is positive outside $M$, hence kills $R$ by its strictly negative $b$-degree. The model for $\tau$ on $R$ therefore has its inertia-fixed kernel embedded Frobenius-equivariantly into that for $\pi$ on $\rho$. This proves (7) and the theorem, using the direct sum and embeddings in §5.3 and the shell version of (S2).

The Weyl stabilizer assumption enters at two distinct steps. It makes Borel multiplicities at most one, and forbids differences of the active coroots from being coroots. The argument does not treat the singular case in general.

## 6. A relaxation of regularity

In fact §5 extends to
$$
 \theta\circ\alpha^\vee\ne1 \qquad(\alpha\in\Phi).
 \tag{9}
$$
This permits a Weyl stabilizer. We detail the extra representation-theoretic inputs and the extension argument, since multiplicity one is no longer available.

### 6.1. The Borel Jacquet action

Use the ordinary unnormalized standard intertwining operators for normalized split principal series, their integral formula in the convergence chamber, rational continuation in the unramified variable and factorization along reduced words (Hsu–Yao §2.5 and the references there). Under (9) these operators are regular at $\theta$. Indeed in a simple factor, writing $\chi$ for the current character, the tail in the rank-one integral at the identity is, up to a fixed constant, the integral for large $|x|$ of
$$
 |x|^{-1}(\chi\circ\alpha^\vee)(x^{-1})\,f(1).
$$
This follows by the usual rank-one matrix factorization of the Weyl representative times the upper unipotent with entry $x$ into a Borel element with torus part $\alpha^\vee(x^{-1})$ and a lower unipotent tending to $1$. A fixed unit in the representative only gives a constant. The compact-picture level is uniform, and the same argument works on right translates by the maximal compact. The tail vanishes for a ramified restriction and otherwise has possible pole only for trivial restriction, by geometric summation. Factorization now proves regularity for all $w$.

Evaluation at $1$ after each such operator is a Jacquet functional with character $w\theta$. These functionals are independent even for coincident characters. On the Bruhat cell integrated by that operator the restriction is the nonzero cell integral, and the functional is supported in its closure. More explicitly, on a section supported away from the closure the integral is identically zero by continuation. On a section supported away from the boundary of that cell, its restriction to the cell has compact support and the ordinary integral continues unchanged. To isolate a functional in a proposed dependence, take a maximal cell under inclusion of closures among its nonzero terms. Near an interior point choose a compact open set disjoint from the boundary and all other participating closures, and a locally constant section with nonzero integral on this cell. One may choose these sections in the compact picture, keeping the support and the level fixed in the character variable. This forces the indicated coefficient to vanish. The geometric lemma gives dimension $|W|$, so this is a basis of the dual. Thus the Borel Jacquet module of the principal series, and hence that of $\pi$, is semisimple as a torus module.

### 6.2. Detecting the whole support summand

The arguments in §§5.1–5.2 work unchanged under (9) with multiplicity statements omitted. If crossing a wall gives the same character, no intertwining assertion is needed for that crossing. Partition $r_P\pi$ by Bernstein support as before, writing $J$ for one summand, possibly reducible. Every simple constituent has all the Borel characters obtained by the allowed chamber crossings inside $M$. In particular choose $\xi,L$ as in §5.3. Every simple constituent of $J$ has $\xi$ in its Borel Jacquet module, by the same convex sign-region argument applied starting with that constituent.

Let $Y$ be the **entire** summand of the normalized $L$-Jacquet module of $J$ with $L$-support $(T,\xi)$, using the corresponding standard parabolic of $M$. Projection to this summand gives by adjunction a map
$$
 J\longrightarrow i_L^M Y.
$$
It is injective. Otherwise some simple submodule of its kernel would have zero projected Jacquet map by naturality of adjunction. Exactness and the occurrence of $\xi$ in its Borel Jacquet make this impossible.

Every simple constituent of $Y_0=Y|\cdot|^{-\delta}$ has the same unitary central character and meets the strict Casselman inequalities by §5.3. In fact the center acts by that scalar on the **whole** of $Y_0$. Its Borel Jacquet module is semisimple by §6.1 and transitivity, so every central element minus the scalar acts by zero there. The image of such an endomorphism has zero Borel Jacquet module by exactness. A nonzero image would have a toral-support simple constituent, which is impossible.

Use now the finite-length version of Casselman's square-integrability criterion with unitary central character (as stated in Hsu–Yao Theorem 5.7). All coefficients of $Y_0$ are square-integrable modulo center since the strict exponent inequalities hold on the constituents and hence on the entire module by exactness. Consequently $Y_0$ carries a positive invariant inner product. For example choose finitely many generators of its smooth dual, take the coefficient functions against them, and sum the ordinary $L^2$ pairings modulo the center. This is definite because their translates separate vectors. An invariant submodule has an algebraic invariant orthogonal complement by admissibility. For a vector fixed by a compact open group, project it onto the fixed vectors in that submodule, a finite dimensional space. Its difference from that projection is orthogonal to the whole submodule by averaging. It follows that $Y_0$ is a direct sum of unitary discrete series.

The calculation of §5.4 applies to each summand. The injection of $J$ above and the usual smooth extension of functionals by compact averaging prove (D) for the original module. This argument retains all its possible extensions. If (9) fails the pole calculation in §6.1 no longer provides a basis, and §5.1 can also fail.
