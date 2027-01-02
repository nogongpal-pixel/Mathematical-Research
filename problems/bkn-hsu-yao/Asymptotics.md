# From parabolic asymptotics to locality

**Model ID:** GPT-6 (exact ID unavailable)

This is a written argument with external inputs for Hsu–Yao 1.5. It is not a Lean formalization. It uses the Jacquet condition (J) in the [Jacquet comparison](Jacquet.md). All determinants, characters and twists below use the normalization of [Hsu and Yao, arXiv:2607.28507v2](https://arxiv.org/pdf/2607.28507v2) (HY), §§2.8–2.10 and 4.3.

## Scope and inputs

Take a split connected reductive group over a finite extension of $\mathbb Q_p$. Assume HY (G), and use the actual local factors for the chosen datum. Assume the same inputs at each step on split Levi subgroups, for the restricted representations and their nonzero degree-zero summands described below.

1. Use translation and normalized constant-term stability and compact support on the monoid, HY Corollaries 4.11.2, 4.11.3 and 7.1.1. Use the ordinary functoriality of factors for direct sums, conjugation and unramified twists, and the determinant description in HY §2.10.
2. Use the split group Bernstein asymptotics statements made precise in §2 below. The construction in [Bernstein.md](Bernstein.md) and Appendix E supplies the two needed properties, including the support bound, under the standard inputs there.
3. Use (J) for every proper standard parabolic and every relevant inducing family. Our $P$ is the parabolic **opposite** to the one relative to which the exposing character is dominant. Thus our Jacquet module is $r_P$, exactly the module in (J) after switching names of opposite parabolics.

**Conditional conclusion.** Every locally constant multiplier on $X_\rho(F)$ preserves $\mathcal S_\rho(G(F))$. In particular the Jacquet comparison in the accompanying note applies to products of general linear groups with the usual segment parameters. The proof for those products is the same block by block, including when $\rho$ couples the factors. For general split groups one must also assume the full-face input (Q) of §4 when needed. For arbitrary discrete inducing data the remaining issue is to control the coefficients on the relevant faces. The [regular type G₂ calculation](G2regular.md) obstructs imposing (J) even for the averaged choice below. The inverse determinant still clears the relevant coefficient on that ray under the stated parameter hypothesis. See also the [geometric comparison](Springer.md) and the [higher-rank graph argument](Lifting.md). The latter controls the pairing (7) in the unramified principal block, conditional on its parameter and geometric inputs and on the cut Levi function already lying in the required space. See [§6 of the article](paper/main.tex) for a sufficient condition using finite-dimensional coefficient algebras, including a multiplicity test for a torus Levi. The [residual quotient argument](Quotient.md) proves (Q) under compatibility of semisimple parameters with direct products and central isogenies.

For split groups of type A, [TypeA.md](TypeA.md) verifies (J) and (Q) using the stated projected general linear parameters, including on the smaller Levi subgroups. The external analytic and geometric inputs still apply.

We prove this by induction on $\dim\rho$. The relevant induction is on the representation, even when the boundary chart retains the whole group.

## 1. A fixed height

Let $M$ be a standard Levi, let $b$ be a rational character of $M$ nonnegative on all the weights of $\rho$, and put
$$
 R=(\rho|_{{}^LM})_{b=0},\qquad a(m)=v(b(m)),\qquad d(m)=v(\nu(m)).
$$
Here the degree is for the central dual cocharacter $b^\vee$. On a split group the Weil action preserves each degree. We work with $M(F)$ and suppress the field in integrals.

For $p\in\mathcal S_{\rho|_{{}^LM}}(M(F))$, every height cut $1_{a=c}p$ belongs to $\mathcal S_R(M(F))$ if $R\ne0$. To see this, in each test (S2) write the inverse factor as $D_0D_+$, where $D_0$ is the inverse factor for $R$ and the nonconstant monomials in $D_+$ have positive $b$-degree. Since $b$ is regular on the Levi monoid, $a$ is bounded below on the support of $p$. Twist the test variable by $z^{v\circ b}$ with $|z|=1$. The height rows of $D_0 I$ for the test integral $I$ are obtained recursively from $D_+D_0 I$, starting below the lower bound. Each row is Laurent polynomial in the original test variables, since $D_+$ has constant term one as a polynomial in $z$. Fourier extraction is justified by (S1). This says exactly that the height cut has the required denominator for $R$. The other conditions follow by domination and uniform smoothness. The positive cones use the same $\nu$ by HY Definition 2.6. This strengthens the conclusion of the character cut argument by keeping *only* the zero-height factor.

When $R=0$, $b$ is strictly positive on the nonzero weight cone. Each height cut then has compact support in $M(F)$ by Cartan decomposition and the monoid support bound. More explicitly the pairings of the Cartan exponents on the support with every character in the dual cone are bounded below, by the toric closure in HY §7. For any character $\beta$ of the split torus, both $Nb\pm\beta$ are in the dual cone for large $N$, so a fixed height bounds both signs of $\beta$. The same reasoning with $\nu$ shows that $d$ is bounded below and each $d$-shell is compactly supported on the group for every function under consideration in the original Schwartz spaces.

## 2. A parabolic row of a general Schwartz function

Fix $P=MU$ containing the chosen Borel, with opposite $\bar P=M\bar U$. Let $b$ be anti-dominant and take $M$ to have precisely the simple roots orthogonal to $b$. Thus $b$ is strictly negative on the positive coroots outside $M$. Continue to assume $b$ nonnegative on the weight cone. Put $\delta=\delta_P$.

Write $Y_P=(G/U\times G/\bar U)/M$ with the diagonal right action of $M$. To specify the inversion convention, let $B_P^*$ be the dual Bernstein map for the usual action $(g_1,g_2)\cdot x=g_1xg_2^{-1}$ on $G$. Set
$$
 p^\vee(x)=p(x^{-1}),\qquad \mathcal A p=B_P^*(p^\vee).
$$
Inversion takes Haar measure to Haar measure. The action on the input of $\mathcal A$ is now $(g_1,g_2)\cdot x=g_2xg_1^{-1}$. The point $(1,m)$ corresponds to $m^{-1}$ for the usual action and to $m$ after inversion. On the degeneration the action continues to be by left translation on the two coordinates. In particular $(m^{-1},1)$ and $(1,m)$ represent the same point. For every parabolic we take as external inputs the following precise forms of asymptotic comparison and support.

* It is $G\times G$ equivariant. For inputs invariant on both sides by a fixed congruence subgroup, $\mathcal A p(1,m)=p(m)$ whenever the $M$-dominant Cartan exponent $\mu$ of $m$ has $\alpha(\mu)$ sufficiently large for every simple root outside $M$. The bound depends only on the level. This is the deep double-coset identification of [Bezrukavnikov–Kazhdan, arXiv:1112.6340v4](https://arxiv.org/pdf/1112.6340v4), §5.3, Lemma 5.5, in dual form. Use matching measures on the group and degeneration. Equivalently, define the value of the dual map by pairing against the probability measure of the compact orbit at the indicated point. In these conventions $mUm^{-1}$ contracts in the deep direction and $\bar U$ contracts under $m^{-1}$.
* If $e$ is a normalized compact open averaging idempotent, $\Xi=\mathcal A e$ has bounded support in the affine closure of $Y_P$. We use [J. Wang, arXiv:1609.00400v2](https://arxiv.org/pdf/1609.00400v2), §2.7.1, together with Proposition 2.3.5 and Corollary 2.3.14. In particular the $M$-dominant exponents of $m$ for which $\Xi(1,km)\ne0$, $k\in K$, lie in
$$
 B_0-\sum_{\gamma\in\Phi^+\setminus\Phi_M^+}\mathbb R_{\ge0}\gamma^\vee
 \tag{2}
$$
for a bounded set $B_0$. The sign follows from Wang (2.3), using the second coordinate. The bounded-support statement is used here as an external input for general parabolics. The direct statement in Bezrukavnikov–Kazhdan §7 is for Borels. Compare also [Sakellaridis–Venkatesh, arXiv:1203.0039v4](https://arxiv.org/pdf/1203.0039v4), Proposition 5.4.5 and §5.5 on affine degenerations. We do not use an extension of the inversion identity of Bezrukavnikov–Kazhdan Theorem 7.6.

For clarity, in the group case the distinction in Sakellaridis–Venkatesh §5.5, pp. 85–86 between the weights of the original affine variety and the weights of its degeneration creates no loss here. In characteristic zero, the coordinate ring
$$
 F[Y_P]=F[G/U\times G/\bar U]^M
$$
has the same $G\times G$ highest weights as $F[G]$. Indeed, for simple modules $V_\lambda,V_\mu$, $V_\lambda^U$ is simple of $M$-highest weight $\lambda$, and $(V_\mu^*)^{\bar U}$ is dual to $V_\mu^U$. Thus $M$-invariants pair exactly the matching indices in the two algebraic Peter–Weyl decompositions, with multiplicity one. The affine degeneration used there consequently controls the full coordinate ring. This explains use of the boundedness input for the canonical affine closure in Wang's criterion. The inversion above fixes $e$, so it does not alter that support input.

**Row lemma.** For $f\in\mathcal S_\rho(G(F))$ and every fixed $c$, there exists $p_c\in\mathcal S_R(M(F))$ such that
$$
 p_c(m)=1_{a(m)=c}\delta(m)^{-1/2} f(m)
 \tag{3}
$$
when $m$ is deep as above. For $R=0$ take $p_c$ compactly supported and locally constant. For $M=G$ this follows from §1.

For a proper Levi let $e$ be the normalized indicator of a sufficiently small congruence subgroup fixing $f$ on both sides. For each compact shell $f_j=f1_{d=j}$, equivariance and $f_j=f_j*e$ give
$$
 \mathcal A f_j(1,m)=\int_G f_j(y)\Xi(1,y^{-1}m)\,dy .
$$
This is a compact average for every $j$. Write $y=\bar u w k^{-1}$ with $\bar u\in\bar U$, $w\in M$, $k\in K$. The Haar factor is $\delta_{\bar P}(w)^{-1}$. The $\bar u$ disappears from $\Xi$ since it occurs on the right of an element in $G/\bar U$. Using the normalized constant term of HY §2.8 gives
$$
 \delta(m)^{-1/2}\mathcal A f_j(1,m)
 =\int_K \int_M p_{j,k}(w)\,\kappa_k(w^{-1}m)\,dw\,dk ,
 \tag{4}
$$
where
$$
 p_{j,k}=(x\mapsto f_j(xk^{-1}))^{(\bar P)},\qquad
 \kappa_k(v)=\delta(v)^{-1/2}\Xi(1,kv).
$$
Indeed in the order $\bar u w$ the constant term uses $\delta_{\bar P}(w)^{-1/2}$ in front of the integral. The remaining factor $\delta(w)^{1/2}\delta(m)^{-1/2}$ is exactly the one in $\kappa_k$. The pair of functions has finitely many possibilities as $k$ varies by compactness and invariance under a common normal congruence subgroup of $K$.

Let $p_k$ be the same constant term for $f$. Then $p_{j,k}=1_{d=j}p_k$ since $\nu$ is trivial on $\bar U$ and has unit norm on $K$, and $p_k$ belongs to the Levi Schwartz space by the inputs. By (2), $\kappa_k$ has height bounded below and compact support at every fixed height. This uses strict positivity of $b$ on each negative off-Levi coroot. Thus on $a(m)=c$ the right side of (4) summed over $j$ becomes the finite average of the finite sums
$$
 \sum_{r+s=c}(1_{a=r}p_k)*(1_{a=s}\kappa_k).
 \tag{5}
$$
The two lower bounds make the sum finite. For fixed $m$ the integration in each term is over a compact subset of $M$, intersecting only finitely many $d$-shells. Thus this step needs no convergence assertion for the asymptotics map on an infinite sum. Expression (5) lies in the required space by §1 and translation stability, since convolution by a compact smooth function is a finite linear combination of translations at any fixed level. It is zero outside $a=c$. Uniform deep agreement for the $f_j$ proves (3).

For any smooth coefficient $C(g)=\langle\pi(g)v,w\rangle$, equivariance gives similarly
$$
 \delta(m)^{-1/2}\mathcal A C(1,m)
 =\langle(r_P\pi)(m)v_P,w_P\rangle .
 \tag{6}
$$
In fact the pairing $(v,w)\mapsto\mathcal A C(1,1)$ kills the $U$-differences in $v$ and $\bar U$-differences in $w$, by the stabilizer of $(1,1)$. It is invariant under the diagonal $M$. Fixing $w$ gives a smooth functional on the $U$-coinvariants since $w$ has an open stabilizer. The factor $\delta^{-1/2}$ implements normalized Jacquet action. In the deep range one may replace $\mathcal A C(1,m)$ by $C(m)$.

## 3. Neighborhoods of boundary points

Let $T$ be the split torus, $C_\rho$ the cone generated by the weights, and $\mathscr F$ a face. The toric idempotent $e_{\mathscr F}$ has value $1$ on the regular torus characters annihilating $\mathscr F$ and $0$ on the others. It is enough to work near these idempotents and their two-sided translates. Indeed every point in the compact closure of the support is a limit of $k_i\mu_i(\varpi)k'_i$. Pass to convergent subsequences of the two compact factors. In the toric closure of $T$, values of any finite list of character generators converge, each to zero or to an eventual fixed power of $\varpi$. The characters with nonzero limits form a face of the dual monoid by multiplicativity, hence the annihilator of a face $\mathscr F$ in $C_\rho$. Choosing any sufficiently late $\mu_i$ supplies the torus translate matching every nonzero limit. The face $\{0\}$ corresponds to the group itself.

Choose $b$ integral exposing $\mathscr F$, in the relative interior of its normal cone, averaged over the Weyl stabilizer of the face and multiplied by a common denominator. The result still exposes precisely $\mathscr F$. By Weyl conjugacy we can take it anti-dominant. Put $J=\{\alpha\in\Delta:b(\alpha^\vee)=0\}$ and let $M$ be the standard Levi with these simple roots. For $\mathscr F\ne\{0\}$ proper, the weights in $\mathscr F$ give a nonzero $R$ of strictly smaller dimension than $\rho$.

If $\mathscr F=C_\rho$, the support can approach this idempotent. This case needs separate attention. We may assume $h(e_{C_\rho})=0$ after subtracting a constant **only if the full face corresponds to a single point orbit**. We address the general full-face case in §4. In the present section we use a proper face.

There is a morphism
$$
 \iota:X_{R,M}\longrightarrow X_{\rho,G}
$$
extending the inclusion of $M$. Here and below one uses the split normal reductive monoids of HY §7. To verify the extension, every regular function on $X_{\rho,G}$ restricts on $M$ to a sum of matrix coefficients of $M$-representations with weights nonnegative on $\mathscr F$. Indeed use finite-dimensional translation spans and restriction to the torus, where all their weights are in $C_\rho^\vee$. A representation of $M$ with all weights in $\mathscr F^\vee$ extends to $X_{R,M}$ by the highest-weight criterion. In characteristic zero this also follows directly from HY (7.0.1): add its simple summands to a generating list for the dual cone. The normalization is still the same monoid, with those matrix entries regular. The same reasoning will be used for $G$.

Take an irreducible $G$-representation of lowest weight $b$, a lowest-weight vector $v_b$ and a dual functional $\ell_b$ of weight $-b$ with $\ell_b(v_b)=1$. All weights lie in $C_\rho^\vee$ since they lie in the convex hull of the Weyl orbit of $b$. Thus the representation extends to $X_\rho$. Put $\Delta_b(x)=\ell_b(xv_b)$. Its value at the idempotent is $1$. On $G$ its nonzero set is the open cell
$$
 g=u m\bar u,\qquad u\in U,\quad m\in M,\quad\bar u\in\bar U ,
 \qquad\Delta_b(g)=b(m).
$$
This follows from the two opposite parabolic stabilizers of the lines, or from Bruhat decomposition. The ratios $gv_b/\Delta_b(g)$ and $\ell_b g/\Delta_b(g)$ give the two opposite affine flag charts and recover $u,\bar u$ continuously. They approach the distinguished vectors as $g$ approaches $e_{\mathscr F}$, so $u,\bar u$ approach $1$. Hence $m=u^{-1}g\bar u^{-1}$ approaches $e_{\mathscr F}$ in $X_\rho$. In particular $a(m)=0$ near this point.

The following depth assertion is essential. For $\alpha\in\Delta\setminus J$, it is impossible for $\alpha$ to vanish identically on $\mathscr F$, since then the reflection would stabilize $\mathscr F$ and fix $b$ by averaging. Since $s_\alpha b=b+c\alpha$ with $c>0$ is nonnegative on the cone, $\alpha$ is nonnegative on $\mathscr F$. The subgroup $W_J$ stabilizes $\mathscr F$. Average a relative interior point of $\mathscr F$ over $W_J$ to obtain $\lambda$ in the relative interior. Then $\beta(\lambda)=0$ for $\beta\in J$, and $\alpha(\lambda)>0$ for every $\alpha\notin J$.

The weight $b+\alpha$ occurs in the lowest-weight representation by the simple root string. The $M$-submodule generated by its weight space has all weights in $b+\alpha+\mathbb Z J$, so they all pair strictly positively with $\lambda$. Consequently $e_{\mathscr F}$ acts by zero on this entire submodule. If $m$ approaches $e_{\mathscr F}$, the same matrices tend to zero. Writing $m=k_1\mu(\varpi)k_2$ with $k_i\in K_M$ and $\mu$ $M$-dominant, compactness of $K_M$ and its inverses implies $(b+\alpha)(\mu)\to+\infty$. As $b(\mu)=0$ locally, every $\alpha(\mu)$ outside $J$ tends to $+\infty$. Every positive root outside $M$ therefore tends to $+\infty$ as well. This proves that any prescribed depth in (3) and (6) is reached on a sufficiently small neighborhood. If $M=G$ there is no depth condition or unipotent variable.

## 4. The full-face orbit

Here the group of units of the coordinate monoid of the toric closure has character lattice $C_\rho^\perp\cap X^*(T)$. When the cone spans the ambient cocharacter space this lattice vanishes and $e_{C_\rho}$ is a zero fixed by the two group actions. In general one needs control on a residual group factor. The following reduction uses only the geometry of the full face and (S2).

Let $H$ be the connected normal subgroup of $G$ whose torus cocharacter space is the span of $C_\rho$. It exists because this span is rational and Weyl-stable, hence the sum of a central subspace and the coroot spaces of a union of simple components. Take the saturated torus and the corresponding connected semisimple factors. Put $D=G/H$, and write $p:G\to D$. Every matrix coefficient of a representation factoring through $D$ extends to $X_\rho$ since its weights annihilate $C_\rho$. Thus $p$ extends, and $e_{C_\rho}$ maps to the identity of $D$. On any irreducible $G$-representation extending to $X_\rho$, either all weights annihilate the cone, or none do. Indeed the extremal weights form a single Weyl orbit and lie in the dual cone. If no extremal weight vanishes on the cone, all evaluate strictly positively on a fixed relative interior point, as do their convex combinations. Thus $e_{C_\rho}$ acts by the identity on representations through $D$ and zero on the others. The two-sided translates of this idempotent are consequently separated exactly by their images in $D$.

For the full-face argument below we impose the following input when needed.

**(Q)** Smooth locally constant multipliers through $D(F)$ preserve $\mathcal S_\rho$. This is automatic when the span is the entire cocharacter space. For split tori $D$ it follows from the character cut argument with compatibility under unitary character twists, using a basis of the character lattice of $D$ and the compact support bound. For products of general linear groups a verification including the possibility of an unused semisimple component is given below.

On the compact support closure the part of the full-face orbit is closed. In fact it is cut out by setting to zero the matrix coordinates of all nontrivial-on-$H$ summands in a finite generating representation, with the remaining coordinates providing $p$ and separating the full-face points. One can also see this from the toric description above by adjoining a nonvanishing matrix coordinate for every proper face, using a character strictly positive somewhere on $C_\rho$ and zero on that face. Therefore the restriction of $h$ to this compact part descends via $p$ to a locally constant function on a compact subset of $D(F)$. Extend it by finitely many compact open sets to a locally constant function on $D(F)$. Subtracting its pullback using (Q), we can arrange that $h$ vanishes in a neighborhood of the whole full-face part of the support.

### The full-face input for products of general linear groups

Take $G=\prod_i\mathrm{GL}_{n_i}$. Here we use the usual compatibility of the general linear correspondence with central characters, twists and direct sums for induced data. Write $A$ for the indices whose traceless cocharacter subspace is nonzero and contained in the span of $C_\rho$, and $B$ for the rest. The natural representation of each permutation group on the traceless subspace is irreducible, and its moving part splits off by subtracting the Weyl average in that factor. Thus all weights on a factor in $B$ are constant tuples. Equivalently $\rho$ factors through determinant on each such dual factor, with possibly different determinant powers on different summands.

Write $G_B=\prod_{i\in B}\mathrm{GL}_{n_i}$ and $Z_B$ for its center. Modding out the derived groups on $A$ gives
$$
 D_0=(\mathbb G_m)^A\times G_B,\qquad Z_0=(\mathbb G_m)^A\times Z_B,
$$
where the first coordinates are determinants. The image $H'$ of $H$ is a split subtorus of $Z_0$, and $D=D_0/H'$. In cocharacter coordinates the image of each weight $\lambda$ in $H'$ is
$$
 ((\textstyle\sum_j\lambda_{ij})_{i\in A},\ (k_i)_{i\in B}),
 \qquad \lambda_{ij}=k_i\quad(i\in B).
 \tag{8}
$$

We only need the multiplier on the compact image of the support closure in $D(F)$. The map to $G_B(F)/Z_B(F)$ has local continuous sections given by choosing a representative matrix in each factor with one specified nonzero entry scaled to one. Cover the compact projected set by finitely many such charts and refine by disjoint compact opens. On each, points of $D(F)$ above the chart are uniquely described by the chosen section and a point of $(Z_0/H')(F)$. The latter is a split torus. On the compact set in question, any locally constant function is a finite sum of products of a locally constant function of the angular coordinate and a unitary character of the torus. Indeed first use clopen boxes and on the torus use finite Fourier inversion for units and a large finite cyclic quotient in each valuation coordinate, separating the finitely many valuations present.

Pulling back, it suffices to handle
$$
 \eta_A(\det g_A)\,H_B(g_B),
 \qquad H_B(zg)=\eta_B(z)H_B(g),\quad z\in Z_B(F),
$$
where $(\eta_A,\eta_B)$ is unitary and trivial on $H'(F)$. The angular factor of $H_B$ may be taken supported in a compact subset modulo center. In particular this procedure also retains finite central ambiguities that would be lost by using only adjoint coordinates and ordinary group characters.

Fix a unitary unramified parameter in an (S2) test, and first take a pure tensor of coefficients across the factors. In the $A$ factors twist the test by the unitary characters $\eta_A$ of determinant. In the $B$ factors let $\omega$ be the original central character. After multiplying the coefficient by $H_B$, it has unitary central character $\omega'=\omega\eta_B$. On the inverse image of a compact open subset of $G_B(F)/Z_B(F)$ containing the projected support of $f$, this product is a finite sum of coefficients of normalized inductions from unitary discrete data with central character $\omega'$.

Here is a proof of that interpolation assertion. Fix a sufficiently small bi-invariance level preserving the compact open set and the function on it. The space of such restrictions with central character $\omega'$ is finite dimensional, with basis given by the finitely many allowed double cosets modulo center. If restrictions of coefficients do not span it, there is a nonzero smooth function $b_0$ of inverse central character, compactly supported modulo center, annihilating all those coefficients under integration modulo center. This follows from the perfect pairing of these two finite-dimensional spaces by the double-coset volumes. One may test against all coefficients since averaging both sides at the chosen level preserves the pairing.

Lift $b_0$ to a compact function $b_1$ by multiplying by the indicator of
$$
 0\le v(\det g_i)<n_i\qquad(i\in B).
$$
Each central orbit meets this set modulo exactly the central units. For any tempered induced family with unitary parameter, if its central character on these units is wrong, its integral against $b_1$ is zero by unit averaging. Otherwise twist by unitary unramified determinant characters to obtain central character $\omega'$. The twisted coefficients integrate to zero against $b_1$ by the choice of $b_0$. Vary each twist by every $n_i$-th root of unity on a uniformizer, retaining the same central character. Finite Fourier inversion over the displayed valuation ranges implies vanishing in each determinant shell separately, hence also for the original untwisted coefficients. Plancherel injectivity (HY Theorem 2.4) forces $b_1=0$, a contradiction. This proves interpolation.

The new inducing data have the same inverse factor in the common degree variable $t$ as the original ones. Indeed on a $B$ factor the determinant of its full Weil–Deligne parameter gives exactly the central character, including for induced data. Its change is $\eta_B$. On an $A$ factor the parameter is twisted by the scalar character from $\eta_A$. On each weight space the resulting change is the value of $(\eta_A,\eta_B)$ along (8), which is trivial. The nilpotent on the $B$ factors acts trivially after determinant and the $A$-twists leave their nilpotents unchanged. Hence the local factors agree as asserted.

The equality of coefficient sums on the support persists on all degree shells after multiplication by $t^{d(g)}$. For each unitary parameter the degree series for the cut therefore becomes a Laurent polynomial after multiplication by its own inverse factor, by (S2) for $f$ and the same shell comparison as in the Jacquet note. For general vectors use finite sums of pure tensors in the smooth compact picture. The Baire argument in that note gives the full multivariable (S2). Boundedness and uniform smoothness on the support give the other requirements. This proves (Q) for products of general linear groups, including after restriction to further Levi subgroups.

## 5. The local integral

Fix an inducing family and generic unitary parameter as in (J). Work with any fixed pair of compact-picture vectors. For all shell comparisons the variable $t$ multiplies a coefficient by $t^{d(g)}$. The compact invariance and depth requirements can thus be imposed before varying $t$. We may use different finite partitions for different generic parameters.

After §4, the relevant compact set is covered by group neighborhoods with compact closure inside $G$, and translates of the neighborhoods of §3 for nonzero proper faces. Translate back, absorbing translation into $f$, the coefficient and the multiplier. The shift of $d$ is constant and has no effect on Laurent finiteness. Take the neighborhoods small enough that the variables $u,\bar u$ belong to fixed compact open subgroups $U_0,\bar U_0$ trivial on the appropriate sides of both $f$ and the chosen coefficient. Impose the depth bounds of (3) and (6). Use a finite disjoint compact open refinement, absorbing the pieces into $h$. The on-group compact pieces contribute only Laurent polynomials.

Consider one remaining piece and write $h$ for its localized multiplier. Define the locally constant function on $X_{R,M}(F)$
$$
 H_M(x)=\int_{U_0\times\bar U_0}h(u\iota(x)\bar u)\,du\,d\bar u .
$$
Local constancy follows by compactness of the product of integration groups and continuity of the action. The Haar density on $u m\bar u$ is a fixed multiple of
$\delta_P(m)^{-1}du\,dm\,d\bar u$, as follows by translating on the left by elements of $M$. Wherever the integrand is nonzero the $M$-variable has height zero and lies in the prescribed deep range. The two normalizing factors in (3) and (6) cancel exactly this density. Thus, up to a fixed scalar, the contribution on every degree shell is the integral on the corresponding Levi shell of
$$
 H_M(m)p_0(m)\ \langle(r_P\pi)(m)v_P,w_P\rangle .
 \tag{7}
$$
There is no restriction on compact type in this calculation. By induction $H_Mp_0\in\mathcal S_R$. Condition (J) and the shell argument of the Jacquet note give (S2), including the exceptional parameters by the polynomial coefficient argument there. When $M=G$ with smaller $R$, the inverse factor for $R$ divides the original one directly. The other conditions follow by domination and a common open compact level, using compactness of the support closure. This proves the claimed conditional induction subject to the inputs, including the full-face qualification.

## Provenance and limitations

The starting repository checkpoint is 4ec3747. The Jacquet input is the accompanying note on exposed faces. These source PDFs were checked for the indicated results.

* HY 2607.28507v2, SHA-256 fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17.
* Bezrukavnikov–Kazhdan 1112.6340v4, SHA-256 875076f75a4621a01aa4b86e171ebb3e0d4aacf73fe690e108c0ac0d0ee5744b.
* Wang 1609.00400v2, SHA-256 cf6a176467518e36bbfed33805130a51ab8e82d658d4de76bff3dcd419e9cfca.
* Sakellaridis–Venkatesh 1203.0039v4, SHA-256 e6b4f15e06503137440e3f23a33ef3a1ce2cea02bc1fef75af69157d57780a78.

The scope is split groups in characteristic zero under the inputs specified. The proof uses the usual characteristic-zero highest-weight theory and normal toric description. It does not justify unrelated assertions about the entire Weil-form correspondence. No priority claim is made.
