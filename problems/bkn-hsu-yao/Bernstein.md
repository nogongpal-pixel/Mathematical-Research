# Relative parabolic asymptotics from a Bernstein center recurrence

<!-- Model ID: GPT-6 (exact ID unavailable) -->

This note supplies (A) of the article and Relative.md for arbitrary relative rank. Its argument uses no comparison of rational points with the split asymptotics map. It gives a proof of the level-uniform agreement and of the negative off-Levi cone bound, including the inversion and the modular normalization. It does not prove (Q) or the remaining discrete pairing hypothesis.

## Statement and standard inputs

Let $F$ be a non-Archimedean local field and $G$ a connected reductive group over $F$. In calculations with group elements write the group symbols for their $F$-points. Use the relative notation and special compact $K$ of Hsu–Yao [HY, §§2.2–2.4](https://arxiv.org/pdf/2607.28507v2). In particular $A_0$ is maximal split, $M_0=Z_G(A_0)$, $W$ the relative Weyl group, and $P=MU$ a standard parabolic, with opposite $\bar P=M\bar U$. Put $E=X_*(A_0)_{\mathbb R}$, $\Delta$ the reduced simple roots and $I$ the Levi simples. Use a $W$-invariant rational positive definite form on $E$. Write $E_D=X_*(A_D)_{\mathbb R}$ and $p_D:E\to E_D$ for the orthogonal projection for every semistandard Levi $D$ with split center $A_D$. The map $H_D$ is defined by $\langle\beta,H_D(y)\rangle=v_F(\beta(y))$ for every rational character $\beta$ of $D$, using restriction to $A_D$. On the resulting valuation lattice the unramified twists separate all Laurent monomials. For $m\in M$ let $\mu_M(m)\in E$ be the $M$-dominant Cartan exponent, so $H_M(m)=p_M\mu_M(m)$. We use $H_{M_0}(\lambda(\varpi))=\lambda$. Put $\delta=\delta_P$ and normalize Jacquet action on $U$-coinvariants by $r_P(\pi)(m)=\delta(m)^{-1/2}\pi(m)$.

Besides ordinary normalized induction, Jacquet modules and their first adjunction, we use the following standard inputs.

* Compatible Cartan decompositions for $G$ and $M$ with $K_M=K\cap M$, as in HY §2.3. In particular an $M$-Cartan representative whose exponent is $G$-dominant has the same $G$-Cartan exponent.
* The Bernstein center theorem, in the form identifying natural central operators on smooth complex representations with regular functions on supercuspidal support components, together with supercuspidal support and its transitivity. See Bernstein–Deligne, *Le «centre» de Bernstein*, 1984. We spell out the functorial and support properties needed below.
* Separation of compactly supported smooth functions by unitary tempered inductions, for example HY Theorem 2.4, and finite length and unitarity of these inductions. These inputs are used with the actual rational groups and their Levis.

Then there is a $G\times G$-equivariant map on functions smooth under both translations
$$
 \mathcal A_P:C^\infty(G)^{\mathrm{sm}\times\mathrm{sm}}
 \longrightarrow C^\infty(Y_P),\qquad
 Y_P=(G/U\times G/\bar U)/M
$$
with simultaneous right $M$ quotient. The rational description agrees with the points of the algebraic quotient. Project to the two flag varieties, where the rational group acts transitively on rational points of each. The fiber over the two standard flags is $(M\times M)/M\simeq M$ by the relative product. The source consists of functions fixed under left and right translation by some compact open subgroup. The point action on $G$ is $x\mapsto g_2xg_1^{-1}$ and the two actions on $Y_P$ are on the left. For every compact open level $J$, all $J$-bi-invariant $f$ satisfy
$$
 \mathcal A_P f(1,m)=f(m)
 \quad\text{if}\quad \alpha(\mu_M(m))\ge C_J\quad(\alpha\in\Delta\setminus I). \tag{1}
$$
Call this the deep range. For $e_J$ the probability idempotent of an open subgroup $J\subset K$,
$$
 \mathcal A_P e_J(1,km)\ne0,\quad k\in K
 \quad\Longrightarrow\quad
 \mu_M(m)\in B_0-\sum_{\gamma\in\Phi^+\setminus\Phi_M^+}\mathbb R_{\ge0}\,\gamma^\vee \tag{2}
$$
with $B_0$ bounded. Use the reduced relative roots here, which give the same cone in the nonreduced case. In particular $v(b(m))$ is bounded below and each fixed-height support is relatively compact when $b$ is anti-dominant and strictly negative on the off-Levi coroots. The construction also gives the normalized coefficient formula used in (A). Only $P\ne G$ needs proof.

## 1. Two elementary uniformities for the relative Cartan decomposition

For $m$ deep, conjugation by $m$ contracts any given compact subset of $U$ uniformly into any given neighborhood of $1$. Indeed $M_0/A_0$ is anisotropic and $M_0(F)/A_0(F)$ compact. Thus in the $M$-Cartan decomposition we can use $\lambda(\varpi)$ with $\lambda-\mu_M(m)$ bounded and compact factors in $M$ on both sides, as in Relative.md §2. Positive off-Levi relative roots tend uniformly to positive infinity on these $\lambda$. To see contraction without a characteristic restriction, take a faithful algebraic representation over a finite splitting field and its $A_0$-weight spaces. Entries of $u-1$ in this decomposition can occur only for weight differences that are nonempty sums of positive off-Levi roots. This follows by writing the unipotent radical over the splitting field as an ordered product of root groups and using torus equivariance of the polynomial entries on a root group. Each summand contracts, uniformly on compact sets. The same reasoning shows contraction of $\bar U$ by inverse powers of a strictly $P$-positive split central element of $M$.

Also, multiplying $m$ on the right by an element of a fixed compact subset of $M$ changes $\mu_M(m)$ by a bounded vector, uniformly in $m$. Here is one justification. Fix a maximal $F$-torus containing $A_0$ in $M_0$ and, over a finite splitting field, a Borel containing this torus inside the chosen minimal rational parabolic. Use finitely many simple algebraic $M$-modules over the splitting field whose lowest weights relative to this Borel in $M$ restrict to a spanning set of $E^*$. Such weights exist since the absolute antidominant cone spans the absolute character space. In each module with lowest weight $\beta$ the logarithm to base $q$ of the operator norm on $m$ is $-\beta(\mu_M(m))+O(1)$, using a weight basis, extending the norm on $F$ and the compact factors just described. For this estimate all other weights differ by nonnegative sums of absolute positive Levi roots whose restrictions are positive relative roots or zero. Right multiplication by a compact set changes each log norm by a bounded amount by submultiplicativity in both directions. These two uniformities require no control on the size of the Levi simple coordinates in (1).

## 2. Central action and a homogeneous polynomial relation

Write $Z_G$ for the Bernstein center and $z^D$ for the central element on a Levi $D$ given by pulling $z\in Z_G$ back along the supercuspidal support map. For any parabolic $Q$ with Levi $D$ we use
$$
 z_{i_Q V}=i_Q(z^D_V),\qquad r_Q(z_V)=z^D_{r_Q V}. \tag{3}
$$
Here and below subscripts on central elements denote their action. For clarity these identities hold on the full modules. For a tempered irreducible $V$ the induction is finite length unitary and splits, so the first identity follows from transitivity of support. It follows also for unitary tempered inductions by the same splitting. The smooth left regular representation $C_c^\infty(D)$ has a separating family of maps to these representations, given by $h\mapsto\tau(h)v$, by Plancherel injectivity. These maps are still separating after induction, by evaluation in the induced-function model. Naturality proves the first identity for this regular representation. It then holds on direct sums and quotients, hence on every smooth representation, since induction is exact and commutes with direct sums by compactness of the flag space. Indeed a smooth vector fixed by $J$ is the image of the normalized idempotent $e_J$ under the equivariant map $h\mapsto\pi(h)v$ from the left regular representation. First adjointness gives the second identity by applying naturality to maps $V\to i_Q V'$ or equivalently $r_Q V\to V'$.

Choose an integral $\lambda\in E_M$ zero on the Levi simples, strictly positive on the other simples, and orthogonal to $E_G$. One obtains it by clearing denominators in a sum of relative fundamental coweights in the coroot span. Put $a=\lambda(\varpi)\in A_M$ and $d_0=|W|$. We need a polynomial for the action of **$a^{-1}$**, with the following coefficients in $Z_G$. At a supercuspidal support $(L,\sigma)$ with semistandard $L$, define
$$
 \begin{aligned}
 h_w(L,\sigma)&=
 \begin{cases}
  \omega_\sigma((w\lambda)(\varpi)^{-1}),&w\lambda\in E_L,\\
  1,&w\lambda\notin E_L,
 \end{cases}\\
 \prod_{w\in W}(X-h_w)&=\sum_{j=0}^{d_0} z_j X^{d_0-j},\qquad z_0=1 .
 \end{aligned} \tag{4}
$$
Here $\omega_\sigma$ is the central character. Within a support family these are regular functions of unramified twists and invariant under self-twists. Rational conjugacy of supports permutes the factors. Indeed after adjusting by an element of the target Levi the conjugating element normalizes $A_0$. Thus the Bernstein center gives the $z_j$, independently of any choice of $L$ in its conjugacy class. The auxiliary value $1$ has exponent zero, which belongs to $\operatorname{conv}(W\lambda)$ because $\lambda\perp E_G$.

The central element of $Z_M$ acting by $a^{-1}$ has eigenvalue $\omega_\sigma(a^{-1})$ on every support in $M$. For a representative $L\subset M$ containing $A_0$, the identity factor in (4) is this value. The pulled-back polynomial therefore kills that central element **in $Z_M$**, by the center theorem. By (3), multiplication by $r_P(a)^{d_0}$ gives, on the Jacquet module of every smooth $(\pi,V)$,
$$
 \sum_{j=0}^{d_0} r_P(\pi)(a)^j\,r_P((z_j)_V)=0 . \tag{5}
$$
We abbreviate $r_P(\pi)(m)$ to $r(m)$ when unambiguous. There is no semisimplification here.

For later use, on any standard Levi $D$ and any irreducible $\tau$ of $D$, the Laurent exponents of $\xi\mapsto z_j^D(\tau\otimes\xi)$ on its unramified twist torus are contained in
$$
                    -j\,p_D\operatorname{conv}(W\lambda). \tag{6}
$$
One uses a supercuspidal support $L\subset D$ of $\tau$. The nonconstant factors in (4) are evaluations at elements with $H_D$ equal to $-p_D(w\lambda)$, and the remaining factors have exponent zero. Products of $j$ factors give (6).

## 3. Backwards extension and the sign of the Jacquet action

Write $c(g)=\langle\pi(g)v,w\rangle$ for a smooth coefficient, where $w$ is in the smooth dual. For $z\in Z_G$ let $zc$ mean the coefficient with $z_Vv$. This depends only on the function $c$. Indeed the coefficient map for fixed $w$ intertwines $\pi$ with right translation $R_g f(x)=f(xg)$ and central actions are natural. Every bi-smooth function occurs as such a coefficient by taking the right regular representation on the right-smooth subspace invariant on the left by a fixing compact open group and using evaluation at $1$. The latter functional is smooth there. Naturality for the left translations commuting with the right action shows that $z$ preserves both levels. Compact support is preserved as well, since $C_c^\infty(G)$ is a subrepresentation for the right action.

For $v,w$ fixed by $J$, (5) means that
$$
 u(v)=\sum_{j=0}^{d_0}\delta(a)^{-j/2}\pi(a)^j(z_j)_Vv
$$
is a finite sum of $U$-differences. The finite list of elements of $U$ can be chosen independently of the representation and the vector. First write such an expression for the universal $J$-fixed vector $e_J$ in the smooth left regular representation, then use the equivariant map $h\mapsto\pi(h)v$. Contracting this list by a deep $m$ and pairing with $w$ kills each difference. Consequently
$$
 \sum_{j=0}^{d_0}\delta(a)^{-j/2}(z_j c)(m a^j)=0 \tag{7}
$$
throughout (1) with threshold depending only on $J$ and the fixed parabolic and $a$. This holds as well with $c$ replaced by any central transform.

For this fixed $J$ define $A_m(c)=c(m)$ on the deep range, and extend backwards to all $m$ by
$$
 A_m(c)=-\sum_{j=1}^{d_0}\delta(a)^{-j/2}A_{ma^j}(z_j c). \tag{8}
$$
This is finite recursion since $\mu_M(ma^j)=\mu_M(m)+j\lambda$. It is unique from the tail, and (7) says that (8) holds even in the deep range. A common smaller level and uniqueness from a common tail prove independence of level and linearity. In particular two such recursions agreeing at all sufficiently large $ma^n$ for **all** central transforms of the input give the same value at $m$.

Put $Q(v,w)=A_1(c)$. It vanishes on $U$-differences in $v$ and $\bar U$-differences in $w$. For the first assertion use $a^n u a^{-n}\to1$ and the invariance of $w$. For the second use $a^{-n}\bar u a^n\to1$ and invariance of $v$. In both cases every central transform has the same vanishing tail since central operators commute with the given difference and preserve the original fixing subgroup. Uniqueness from (8) applies. The same tail argument using centrality of $a$ in $M$ gives
$$
 Q(\pi(m)v,w)=Q(v,\pi^\vee(m^{-1})w)=A_m(c).
$$
Indeed at $a^n$ the corresponding functions, and all their central transforms, have the values at $ma^n$. Thus $Q$ is diagonally $M$-invariant and defines a pairing on normalized $r_P V$ and $r_{\bar P} V^\vee$. For fixed $w$ the resulting functional $w_P$ is smooth by its open stabilizer. In particular
$$
      \delta(m)^{-1/2} A_m(c)=\langle r(m)v_P,w_P\rangle . \tag{9}
$$
This argument used first adjointness and (4), without a canonical-lift or second-adjointness theorem.

Define
$$
 \mathcal A_P c(g_1,g_2)
   =Q(\pi(g_1^{-1})v,\pi^\vee(g_2^{-1})w)
   =A_1\big(x\mapsto c(g_2 x g_1^{-1})\big).
$$
It descends to $Y_P$ by the two difference assertions and diagonal invariance. This proves both equivariance with the point action stated above and $\mathcal A_P c(1,m)=A_m(c)$. The usual point action $x\mapsto g_1xg_2^{-1}$ is obtained by first inverting the input, so in the notation of the article $B_P^*(f)=\mathcal A_P(f^\vee)$ with $f^\vee(x)=f(x^{-1})$. In particular $\mathcal A_P f=B_P^*(f^\vee)$. For $f=f*e_J$, equivariance gives
$$
 \mathcal A_P f(1,m)=\int_G f(y)\mathcal A_P e_J(1,y^{-1}m)\,dy
$$
for compactly supported $f$, a finite sum at the fixed level. This also fixes the normalization in the row lemma.

If a map on compactly supported measures is desired, pair $B_P^*$ with such a smooth measure on $Y_P$. One may average the input on both sides at a common level by equivariance. The measure is a finite sum of multiples of compact orbit probabilities. For each representative, (8) on the averaged translate is a finite linear combination of evaluations of central transforms of that input. On a fixed right level a central operator is integrated against a compactly supported smooth function, by applying it to the averaging idempotent in the left regular representation. Thus the transpose sends smooth compactly supported measures to smooth compactly supported measures. Orbit probabilities give exactly the deep point convention in (1). This defines $B_P^*$ in the stated convention. When comparing with any separately constructed operator one must check the level and orbit normalizations.


## 4. An exact Cartan estimate for the finitely many coefficients

Here is the support step. It is important to avoid an additive error at each multiplication by a central operator. We use (1), (3) and (9), which have been proved for **every** standard parabolic without any kernel support hypothesis.

For $\eta,\nu\in E$ write $\eta\preceq\nu$ if $\nu-\eta$ is in the positive simple-coroot cone. This includes equality of the central projections. Fix an open subgroup $J\triangleleft K$. There exists a number $B$ such that, for $\nu$ dominant with every simple coordinate at least $B$, and $f$ compactly supported and bi-$J$-invariant, one has
$$
 \operatorname{supp} f\subset\{g:\mu_G(g)\preceq\nu\}
 \ \Longrightarrow\
 \operatorname{supp}(z_j f)\subset\{g:\mu_G(g)\preceq\nu+j\lambda\}
                  \quad(0\le j\le d_0). \tag{10}
$$

Fix one $z=z_j$. For each standard $Q=DN$ put $J_D=J\cap D$ and let $h_{z,D}=z^D e_{J_D}\in C_c^\infty(D)$, using the **left** regular representation of $D$ to apply the operator. For every $J_D$-fixed vector the central action equals integration against $h_{z,D}$, again by the equivariant map out of the regular representation. We first claim
$$
 H_D(\operatorname{supp} h_{z,D})\subset -j\,p_D\operatorname{conv}(W\lambda). \tag{11}
$$
For every tempered irreducible $\tau$ of $D$ and unramified $\xi$, integration gives
$$
 (\tau\otimes\xi)(h_{z,D})
    =z^D(\tau\otimes\xi)\,\tau(e_{J_D}).
$$
Indeed the kernel is bi-$J_D$-invariant, and the twist does not change the compact average. By (6) each forbidden Laurent coefficient vanishes. The corresponding compactly supported slice of $h_{z,D}$ therefore annihilates all tempered irreducibles, hence unitary tempered inductions, and must vanish by Plancherel injectivity. This proves (11).

If $m\in M_0$ has $G$-dominant exponent $\mu$ sufficiently deep off $D$, then (9) for $Q$, (3) and (1) give
$$
             (z f)(m)=\int_D h_{z,D}(y)\,\delta_Q(y)^{-1/2} f(my)\,dy . \tag{12}
$$
Indeed $v_Q$ is $J_D$-fixed, and (9) applied at $m$ and $my$ gives the ratio of modular factors shown here. The compact multiplication bound in §1 ensures all $my$ are still deep off $D$ and that $\mu_D(my)$ is $G$-dominant, hence equals $\mu_G(my)$. This requires only a larger threshold independent of $f$. For $D=G$ use integration in the original representation with no depth restriction.

Take $B$ positive and larger than all these finitely many thresholds. To check (10) at $g$ write $g=k_1 m k_2$ with $m\in M_0$ and $\mu=H_{M_0}(m)$ dominant. Absorb the compact factors into $f$, which retains the same level by normality and the same Cartan support. Central operators commute with both translations. Choose $D$ whose simples are precisely $I_D=\{\alpha:\alpha(\mu)\le B\}$. If $(z f)(m)\ne0$, then (12) gives $y$ in the support of $h_{z,D}$ such that $f(my)\ne0$. Write $\eta=\mu_G(my)=\mu_D(my)$. We have
$$
             \eta\preceq\nu,\qquad p_D\eta=p_D\mu+H_D(y).
$$
In particular $p_G\mu=p_G\nu$, by (11) and $p_G\lambda=0$. For each $i\notin I_D$ the fundamental weight $\omega_i$ is fixed by $W_D$ and is dominant. Hence
$$
 \omega_i(\mu)=\omega_i(\eta)-\omega_i(H_D(y))
                    \le\omega_i(\nu)+j\omega_i(\lambda), \tag{13}
$$
using (11) and dominance of $\lambda$. Take the fundamental weights zero on $E_G$.

Put $x=\nu+j\lambda-\mu=\sum_i x_i\alpha_i^\vee$. By (13), $x_i\ge0$ for $i\notin I_D$. For $i\in I_D$ we have $\alpha_i(x)\ge0$ because $\alpha_i(\nu)\ge B\ge\alpha_i(\mu)$ and $\lambda$ is dominant. The contribution of the already nonnegative coordinates to these inequalities is nonpositive, by the off-diagonal Cartan signs. Consequently the Cartan submatrix on $I_D$ sends $(x_i)_{i\in I_D}$ to a nonnegative vector. Its inverse is entrywise nonnegative. For example symmetrize by a positive diagonal and use positive definiteness and the nonpositive off-diagonal entries, pairing against the negative part. Thus all $x_i\ge0$, proving (10). Since adding $j\lambda$ never reduces any simple coordinate, the estimate can be iterated with the **same** $B$.

## 5. Backwards powers and the cone bound

In the polynomial ring over $Z_G$, reduce $X^n$ modulo the monic polynomial in (4), writing the remainder as $\sum_{i=0}^{d_0-1}z_{i,n} X^i$. Do this first with formal indeterminates of weight $j$ in place of $z_j$, and give $X$ weight one. After specialization each $z_{i,n}$ is a linear combination of products of the $z_j$ of total weight $n-i$, with $i\le n$ when nonzero. On $r_P V$ this yields the identity
$$
                   1=\sum_i r(a)^{n-i} r_P((z_{i,n})_V) \tag{14}
$$
by setting $X=r(a)^{-1}$ and multiplying by $r(a)^n$. Thus (9) gives
$$
 A_m(f)=\sum_i\delta(a)^{-(n-i)/2} A_{ma^{n-i}}(z_{i,n}f). \tag{15}
$$
For a fixed $m$ choose $n$ so large that every point on the right is deep at the original common level. The $A$-values there are ordinary evaluations by (1), however large the operators have become.

Apply this to $f(x)=e_{J_0}(kx)$ with $J_0\subset K$ open and $k\in K$. Use a normal open core $J\triangleleft K$ contained in $J_0$ for (10), uniformly in $k$. Choose a fixed dominant $\nu$ in the coroot span with all simple coordinates at least $B$. It dominates zero. The support of $f$ lies in $K$, so iterating (10) bounds the Cartan support of $z_{i,n}f$ by $\nu+(n-i)\lambda$. On the other hand, for $\mu=\mu_M(m)$ and these large $n$,
$$
              \mu_G(ma^{n-i})=\mu+(n-i)\lambda.
$$
If $\mathcal A_P e_{J_0}(1,km)=A_m(f)\ne0$, some term in (15) is nonzero. Cancelling $(n-i)\lambda$ in the support bound gives the uniform estimate $\mu\preceq\nu$.

Finally, for any linear form $\beta$ nonnegative on the positive off-Levi coroots, choose $w\in W_M$ carrying it to the $M$-dominant chamber. Since $W_M$ permutes the positive off-Levi coroots, $w\beta$ is $G$-dominant. Thus
$$
 \beta(\mu)\le (w\beta)(\mu)\le(w\beta)(\nu)
                          \le \max_{v\in W_M}\beta(v\nu)
$$
by $M$-dominance of $\mu$. Separation of closed convex polyhedra gives (2) with $B_0=\operatorname{conv}(W_M\nu)$. Strict positivity of $b$ on each negative off-Levi coroot bounds each nonnegative coefficient at a fixed height, giving the required compactness via the Cartan decomposition.

This proves the relative form of (A). In the row argument it is enough to use this $\mathcal A_P$ itself. In fact equivariance and level-uniform deep agreement uniquely determine the map among maps on bi-smooth functions. To check uniqueness, apply any candidate to coefficients as in (9). Invariance of the base point gives the normalized Jacquet pairing, and (5) then gives (8). Uniqueness follows from its values on the common tail.

## Sources and scope

* [Hsu–Yao, arXiv:2607.28507v2](https://arxiv.org/pdf/2607.28507v2), §§2.2–2.4, (2.3.1), Theorem 2.4. The compatible special compacts and Cartan exponents are used in §4, and only injectivity on compact functions is needed from Plancherel theory. The argument uses the ordinary Bernstein center theorem and supercuspidal support for the groups in question. It makes no characteristic-zero Lie exponential argument.
* [Bezrukavnikov–Kazhdan, arXiv:1112.6340v4](https://arxiv.org/pdf/1112.6340v4), §2.1, §5.3 Lemma 5.5, §7.1 Proposition 7.1 and §8.2 Proposition 8.5. Their setting is split. Lemma 5.5 gives the deep compact orbit comparison. The direct boundedness statement in Proposition 7.1 uses their Borel space $X$. The filtration argument in §8.2 motivates §4 above. We use only the finitely many coefficients (4), prove (10) directly and use (14) in place of their Lemma 8.8.
* [Wang, arXiv:1609.00400v2](https://arxiv.org/pdf/1609.00400v2), §2 begins with split $G$. Equation (2.3) takes the Cartan class of $m_1^{-1}m_2$ for the point $(m_1,m_2)$, so $(1,m)$ has exponent $\mu_M(m)$. Proposition 2.3.5 and Corollary 2.3.14 give the upper bound and negative off-Levi cone formulation, respectively. §2.7.1 asserts boundedness of the dual Bernstein map on compact inputs, referring to Bezrukavnikov–Kazhdan Proposition 7.1. We need no assertion about a general-parabolic extension of their intertwining inversion formula.
* [Sakellaridis–Venkatesh, arXiv:1203.0039v4](https://arxiv.org/pdf/1203.0039v4), §1.7 and Proposition 5.4.5 with §5.5, use the split spherical setting in characteristic zero. Neither this nor the preceding two comparisons is an input for the proof above.

PDF SHA-256 digests in citation order above

* HY `fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17`
* BK `875076f75a4621a01aa4b86e171ebb3e0d4aacf73fe690e108c0ac0d0ee5744b`
* Wang `cf6a176467518e36bbfed33805130a51ab8e82d658d4de76bff3dcd419e9cfca`
* SV `e6b4f15e06503137440e3f23a33ef3a1ce2cea02bc1fef75af69157d57780a78`

The conclusion uses the cited standard inputs. It concerns asymptotics of the group over its ground field. It does not supply the spectral comparison for arbitrary Bernstein components or a Lean formalization.
