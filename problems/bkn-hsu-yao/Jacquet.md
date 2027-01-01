# Jacquet modules and the denominator on an exposed face

**Model ID:** GPT-6 (exact ID unavailable)

This is a written comparison lemma for Hsu–Yao 1.5. It addresses the discrete-series obstruction in the spectral test (S2). It does not construct a boundary chart or prove that arbitrary pointwise cutoffs have the required expansion on such a chart. In particular one cannot simply restrict a Schwartz function to a Levi and apply this lemma.

## Conventions and external inputs

Use [Hsu and Yao, arXiv:2607.28507v2](https://arxiv.org/pdf/2607.28507v2) (HY), §2.4 for normalized induction, §2.10 for local factors, §4.3 for the spectral tests and §5.2 for the geometric lemma. For a split connected reductive group $G$ let $\nu$ have degree one on the weights of $\rho$ as in (G). Work with actual Weil–Deligne factors, compatible with unramified twists and conjugation of Levi data. The arguments below use no assertion of duality for arbitrary Weil actions.

Take an upper standard parabolic $P=MN$ and its opposite $\bar P$. Let $b$ be a rational character of $M$, dominant relative to $P$ and pairing nonnegatively with all the weights of $\rho$. Equivalently the dual cocharacter $b^\vee$ lies in the center of $\widehat M$ and gives nonnegative degrees on the representation. Put
$$
 R=(\rho|_{{}^LM})_{b=0}.
$$
This denotes the degree-zero subspace for $b^\vee$. When $R=0$ interpret its factor as $1$. For a quasi-character variable $t\in\mathbb C^\times$ write $\nu_t(g)=t^{v(\nu(g))}$ and use the same notation on Levi subgroups. Write
$$
 \Pi_\chi=\operatorname{Ind}_Q^G(\sigma\chi),\qquad
 D_\chi(t)=L(0,\sigma\chi\nu_t,\rho|_{{}^LL})^{-1}
$$
where $Q=LU$, $\sigma$ is unitary discrete series modulo center of $L$, and $\chi$ ranges over the unramified twist torus of $L$. The local factor in this notation is that of the inducing datum, exactly as in (S2). In particular $D_\chi(t)$ is polynomial in $t$ with Laurent polynomial coefficients in $\chi$ and constant coefficient $1$, by HY (2.10.3) and (2.10.6).

## A sufficient Jacquet condition (J)

For generic unitary $\chi$ require that every smooth matrix coefficient of the normalized Jacquet module $r_{\bar P}\Pi_\chi$ be a finite sum of coefficients of subquotients of normalized inductions
$$
 J=\operatorname{Ind}_{Q'}^M(\tau\lambda),\qquad Q'=L'U'\subset M,
$$
where $\tau$ is unitary discrete series modulo center and $\lambda$ is an unramified quasi-character. The parabolic in $M$ can be taken standard. Require for each term that
$$
 D'_J(t)=L(0,\tau\lambda\nu_t,R|_{{}^LL'})^{-1}
 \quad\text{divides}\quad D_\chi(t)\quad\text{in }\mathbb C[t].
 \tag{J}
$$
Generic here means outside a finite union of proper algebraic subsets on the twist torus. A subquotient coefficient is also a coefficient of the inducing representation $J$ itself. Lift its vector through a quotient of a submodule and extend the resulting functional on the submodule to $J$. Averaging the extension over a compact open subgroup fixing the functional makes it smooth. This works without semisimplicity of $J$. Knowing just the list of composition factors of the Jacquet module would not suffice in the presence of nonsplit extensions.

The orientation matters. The condition uses $r_{\bar P}$ when $b$ is dominant relative to $P$. Interchanging these requires reversing the dominance convention.

### Why the condition holds for supercuspidal inducing data

For split $G$, assume the usual compatibilities of the local parameters just listed. If $\sigma$ is supercuspidal, the geometric lemma gives a filtration of $r_{\bar P}\Pi_\chi$. Each nonzero layer is the parabolic induction to $M$ of a conjugate of $\sigma\chi$ on a conjugate of $L$ contained in $M$. Indeed proper Jacquet modules of $\sigma$ vanish. Here use the filtration version of the Bernstein–Zelevinsky geometric lemma (Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups I*, §2.12, or Renard VI.5.1), whose semisimplification is HY Theorem 5.8.

The characters of the connected split center $A_M(F)$ on distinct surviving layers are generically distinct. In Weyl notation the layers are indexed by $W_M w W_L$ with $wLw^{-1}\subset M$. The varying part on $A_M$ is pullback of $\chi$ under $w^{-1}:A_M\to A_L$. If two pullbacks agree for all twists, the maps agree on cocharacters, because $X^*(L)\otimes\mathbb Q$ separates the cocharacters of $A_L$. The two representatives then differ on the left by the pointwise stabilizer of $A_M$, namely $W_M$. For distinct indices coincidence is therefore a proper algebraic condition. Off these exceptional sets the central actions split the filtration. Indeed a generic linear combination of finitely many central operators separates the layer scalars, and the product of the corresponding distinct linear factors annihilates the module. The resulting eigenspaces are the individual layers.

By Weyl compatibility the full representation on each inducing parameter gives the same inverse factor $D_\chi$. Its $b$-degree-zero summand is a direct summand preserved by that parameter, so its inverse local factor divides $D_\chi$, as claimed. Induction from a nonstandard parabolic can be put in standard position by conjugation in $M$, which preserves $R$.

## General linear groups with arbitrary discrete inducing data

For $G=\mathrm{GL}_n$ use the standard segment classification and the Weil–Deligne parameter of a generalized Steinberg representation. More explicitly the inputs are the unique irreducible subrepresentation of the descending segment induction, the classification of discrete series by these segments, reducibility for two adjacent twists, and uniqueness of supercuspidal support (Bernstein–Zelevinsky and Zelevinsky, *Induced representations of reductive p-adic groups I, II*). The discrete-series parametrization and its local Langlands convention can also be read in [Getz et al., arXiv:2512.00182v4](https://arxiv.org/pdf/2512.00182v4#page=20), proof of Proposition 3.3, p. 20, which uses the equivalent ascending quotient convention. These are external representation-theoretic inputs.

Write $L=\prod_a\mathrm{GL}_{n_a}$ and $M=\prod_j\mathrm{GL}_{m_j}$ in standard order. Each inducing factor has the form $\sigma_a=\operatorname{St}_{\ell_a}(\eta_a)$ for a unitary supercuspidal $\eta_a$ of $\mathrm{GL}_{d_a}$ with $n_a=d_a\ell_a$. Its list of supercuspidals is
$$
 \eta_a|\det|^{(\ell_a-1)/2},\ 
 \eta_a|\det|^{(\ell_a-3)/2},\ \ldots,\
 \eta_a|\det|^{-(\ell_a-1)/2}.
$$
An unramified twist of this factor multiplies the whole list.

**Segment Jacquet rule.** In upper parabolic order the normalized Jacquet module of a single segment is zero unless each part has size divisible by $d_a$. Otherwise it is the exterior tensor product of the segment representations for consecutive pieces of the displayed descending list, in order. For a lower parabolic read the target blocks in reverse order.

Here are details deriving the rule from the stated inputs. In the full refinement to $d_a$-blocks the Jacquet module of the descending induction has all permutations of its list, each once, by the geometric lemma. The irreducible subrepresentation has the descending order as a quotient of its Jacquet module by Frobenius reciprocity. For two adjacent entries the descending induction is reducible, and any irreducible quotient has nonzero Jacquet module at that refinement by uniqueness of supercuspidal support and the embedding of an irreducible in an induction of supercuspidals. Thus the two-term subrepresentation has only the descending order. For each adjacent pair replace that pair in the full induction by this subrepresentation. The resulting nonzero submodule contains the unique irreducible subrepresentation of the full induction. Its refined Jacquet constituents preserve the order of that pair, by the shuffle description in the geometric lemma. Intersecting the restrictions from all adjacent pairs leaves just the descending order with multiplicity one.

At a coarser parabolic, a non-divisible part gives zero by applying the geometric lemma to the full induction. Otherwise each irreducible Jacquet constituent has support made of the same $d_a$-blocks, hence survives refinement to those blocks by the same support argument. Exactness and transitivity of normalized Jacquet functors now force a single constituent of multiplicity one. Frobenius reciprocity puts each of its factors inside the descending induction on the corresponding consecutive entries. This proves the rule.

**Generic separation.** The geometric lemma for $r_{\bar P}\Pi_\chi$ is indexed by nonnegative integers $n_{ja}$ with row sums $m_j$ and column sums $n_a$. Nonzero layers have $d_a\mid n_{ja}$. In column $a$ cut the segment into pieces of lengths $n_{ja}/d_a$ in target order $j$ from last to first. In each row induce the resulting pieces to $\mathrm{GL}_{m_j}$. The layer is an induction from discrete series with unramified shifts in $M$. If $X_a$ records the value of $\chi_a$ on a determinant of valuation one, the central scalar of $\varpi I_{m_j}$ in row $j$ is a fixed nonzero scalar times
$$
 \prod_a X_a^{n_{ja}} .
$$
Distinct matrices give distinct central characters generically, so the same central splitting argument proves a direct sum of layers. In particular no assumption on semisimplicity at exceptional twists is required.

**Factor comparison.** In Weil–Deligne coordinates a segment is a chain of copies of the Weil parameter of $\eta_a$ twisted by the exponents on its list. The nilpotent maps each copy other than the first to the preceding copy, up to nonzero scalars. In a basis arranged according to a layer, the full Weil representation $r$ is unchanged up to permutation. The layer's nilpotent $N_0$ is obtained from the full $N$ by deleting the arrows across the pieces in each column. This follows from the segment rule and the formula for the parameter of each piece. All retained arrows lie within a row. Since the order of target blocks runs from last to first, every deleted arrow goes from an earlier row to a later row in ordinary matrix order.

First assume $b$ is strictly dominant between different rows of $M$. Thus if $b=\prod_j\det_j^{b_j}$, then $b_1>\cdots>b_s$. The deleted arrows have strictly negative degree under conjugation by $b^\vee$. The differentiated representation sends an operator of degree $c$ to one carrying degree $e$ to degree $e+c$. Because $\rho$ has no negative degrees,
$$
 d\rho(N-N_0)|_R=0,
 \qquad
 \ker(d\rho(N_0)|_R)\subseteq\ker d\rho(N).
$$
Both spaces are stable under the common Weil action $\rho(r(w),w)$. The inclusion survives taking inertia invariants. The local inverse factor is the characteristic determinant of $1-t\operatorname{Frob}$ on these invariants in the kernel of the nilpotent. The degree-one hypothesis is what makes the twist variable precisely $t$. The determinant on the subspace divides the one on the whole space. This gives (J), including all multiplicities and all ramification of $\eta_a$.

The same proof applies when all crossing arrows have strictly negative degree, even without strict dominance on the other pairs. For the general-purpose statement take $M$ to be the full centralizer of $b^\vee$ on the dual side, so distinct rows have strict inequalities. The comparison does not follow by this reasoning if a deleted arrow has degree zero.

## Passage from one variable to (S2)

Here is the precise use of (J). Suppose a function $H$ on $G(F)$ satisfies (S1), its support is bounded below in $d=v(\nu)$, and each $d$-shell on this support has compact closure in $G(F)$. Fix compact-picture vectors in an induced test, and write $Z_d(\chi)$ for its $d$-shell integral. It is a Laurent polynomial in $\chi$ by the compact-picture formula and compactness of the shell. Suppose for every generic unitary $\chi$ these numbers, for all sufficiently large $d$, are finite sums of shell integrals against coefficients of $r_{\bar P}\Pi_\chi$ on $M$, with test functions in $\mathcal S_R(M(F))$. One common finite sum must work for the whole tail at that $\chi$. The test functions and the lower bound of that tail may depend on $\chi$. Require also that each of those test functions have support bounded below in $d$, with compact closure of each shell in $M(F)$. This holds, for example, under HY Corollary 7.1.1 applied to a nonzero face $R$. Indeed $\nu$ extends to the face monoid and its nonvanishing locus is $M$. On the toric closure this follows from strict positivity on the weight generators. Alternatively (7.0.1) may include $\nu$ and enough shifted matrix coordinates to recover a closed embedding of $M$ after inverting $\nu$. After inverting $\nu$ the image is already normal. Compact closure in the monoid therefore implies both shell properties.

There is no need to assume convergence on every shifted central ray. For a fixed face test and unitary discrete inducing datum $\tau$, use a variable $\lambda$ for the entire unramified twist torus of $L'$. Its $d$-shell is a Laurent polynomial $A_d(\lambda)$ by compactness, using fixed compact-picture vectors. Condition (S2) gives the Laurent polynomial $P(\lambda)$ for the normalized integral. At every $\lambda$ in an open domain of absolute convergence, substitute $\lambda\nu_t$ for $|t|=1$. Absolute convergence persists since the twisting character has unit modulus. Comparing Fourier coefficients in $t$ gives
$$
 D'_J(t)\sum_d A_d(\lambda)t^d=P(\lambda\nu_t)
$$
coefficient by coefficient. Each coefficient identity is Laurent polynomial in $\lambda$, so holds at every $\lambda$, including the nonunitary shifts occurring in (J). This comparison uses fixed vectors for all $t$, as twisting by $\nu_t$ is trivial on the compact subgroup. At a particular $\lambda$ one may choose any such vectors, extending them to the full compact picture beforehand.

Then
$$
 D_\chi(t)\sum_d Z_d(\chi)t^d
$$
is a Laurent polynomial in $t$ at each generic unitary $\chi$. Indeed multiply each tail integral by its own $D'_J(t)$ using the face (S2), then apply (J). The omitted finite shells add only Laurent polynomials. The statement also allows a finite sum over several such parabolics with their respective faces.

All coefficients in this last display are Laurent polynomials in $\chi$. If infinitely many were nonzero polynomials, their individual nonvanishing sets would be countably many open dense subsets of the compact unitary torus, since this torus is Zariski dense even locally. By Baire their intersection meets the generic locus. This contradicts pointwise Laurent finiteness. Therefore the formal product has only finitely many nonzero coefficients identically. At $t=1$ the product gives the multivariable Laurent polynomial required in (S2), by comparison in the original region of absolute convergence. Neither interpolation at reducibility points nor uniform bounds on the projectors are needed.

### Formal scope of the Baire step

[Generic.lean](adic/Generic.lean) proves the uniform tail bound on a nonempty Baire space for continuous rows with dense nonzero locus whenever they are nonzero somewhere. [Unitary.lean](adic/Unitary.lean) proves that density on any finite product of actual unit circles when each coordinate slice becomes a polynomial after multiplication by a nonnegative power of that coordinate. The proof first propagates zeros along one arc by polynomial uniqueness, then replaces coordinates one at a time. Thus `BKN.Locality.unitaryTail` needs no assumed density for the individual rows. Its hypotheses still include continuity, this slice description, an open dense generic locus and pointwise eventual vanishing there. Degree indices are natural numbers after shifting by a lower bound. The identification of rows with representation-theoretic shell integrals and extension from the unitary torus to its complexification are written arguments.

## Examples for the determinant monoid in dimension three

For $G=\mathrm{GL}_3$, $\nu=\det$, $\rho=\mathrm{Sym}^4(\mathrm{std})\otimes\det^{-1}$, put $A=(\det g)g$. The height of the leading $k$-minor of $A$ on block diagonal matrices is given by the character
$$
 b=(\det g)^k\det(g_1),\qquad M=\mathrm{GL}_k\times\mathrm{GL}_{3-k}.
$$
On the weight $(i_1-1,i_2-1,i_3-1)$, where $\sum i_j=4$, its value is $\sum_{j\le k}i_j$. The face is $\mathrm{Sym}^4(\mathrm{std}_{3-k})\otimes\det^{-1}$ restricted to $\widehat M$. The two exponents of $b$ are $k+1,k$, so the strictness condition holds for both nontrivial pivots. When the test representation is $\operatorname{St}_3$, its full parameter has exponents $1,0,-1$. The last row block contains the top $3-k$ of these. The highest vector of the fourth power on this block contributes the full top exponent $4$, which is allowed by the original factor. The proof above also covers supercuspidal representations, induced families and ramified twists.

## Provenance

This argument uses HY v2 (PDF SHA-256 `fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17`) and Getz et al. v4 (PDF SHA-256 `1f8a072af9f925348e5c0af412f064ad7db737f8ecc408b9c03f21114567e724`). The segment classification, the filtration form of the geometric lemma and the local Langlands description of generalized Steinberg parameters are external inputs. The assertion is a mathematical comparison with these inputs, independent of a Lean certificate.
