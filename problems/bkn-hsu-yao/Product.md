# Locality for a direct sum on separate semisimple factors

**Model ID:** GPT-6 (exact ID unavailable)

This is a mathematical reduction for Hsu–Yao Conjecture 1.5. It has external inputs and has not been formalized in Lean. Page and equation numbers refer to Hsu and Yao, [Schwartz spaces on L-monoids: non-Archimedean, arXiv:2607.28507v2](https://arxiv.org/pdf/2607.28507v2) (HY). The source PDF SHA-256 is fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17.

## Hypotheses and conclusion

Let $H_1,H_2$ be connected split semisimple groups over a non-Archimedean local field $F$. Write $G_i=H_i\times\mathbb G_m$ and $G=H_1\times H_2\times\mathbb G_m$. Use $\nu$ equal to projection on $\mathbb G_m$ throughout. Let $\rho_i=\widehat z\,r_i$ for algebraic representations $r_i$ of $\widehat H_i$ with trivial Weil action, where $\widehat z$ denotes the identity character of the dual $\mathbb C^\times$. On the dual group of $G$ take

$$
\rho(h_1,h_2,\widehat z)=\widehat z\,(r_1(h_1)\oplus r_2(h_2)).
$$

Take the cited analytic results as inputs, including HY Theorems 2.4 and 4.13. Use the split torus correspondence, temperedness, unramified twisting and the usual product rules for discrete series, normalized parabolic induction and local parameters for the groups and their Levi subgroups. In particular the $L$-factor on each product family is the product of the two $L$-factors with the same central character in both. Use the Plancherel and support results cited below.

Let $p:G_1\times G_2\to G$ send $(h_1,t,h_2,s)$ to $(h_1,h_2,ts)$. Normalize $d^\times t$ so that $\mathcal O_F^\times$ has volume one. We claim that $\mathcal S_\rho(G(F))$ is the **linear span** of the convolutions

$$
\tag{2}
p_!(f_1\otimes f_2)(h_1,h_2,z)=
\int_{F^\times} f_1(h_1,t) f_2(h_2,z/t)\,d^\times t,
\qquad f_i\in\mathcal S_{\rho_i}(G_i(F)).
$$

Moreover, if locality holds on both factors it holds on $G$. In particular this applies to $H_i=\mathrm{SL}_2$ with $r_i$ of highest even symmetric degree $2a_i\ge2$ as in [the rank-one argument](RankOne.md), conditionally on the inputs there. This includes $a_1=1,a_2=2$. There is no assertion for an arbitrary representation coupling both simple groups.

## 1. A criterion in the central Laurent variable

Use the same description for all three groups, temporarily writing them as $H\times\mathbb G_m$. Work with the shifted functions $b=|z|^{1/2}f$, so HY Theorem 4.13 identifies the shifted space with $\mathcal S_\rho^{\rm as}\cap C^\infty_{\rm ac}$. This shift commutes with (2). Fix a compact open subgroup $K$ of $H(F)$ inside the chosen hyperspecial maximal compact, use bi-$K$ invariants, and fix a smooth unit character $\omega$ so that

$$
 b(h,\varpi^n u)=\omega(u)^{-1} b_n(h),\qquad
u\in\mathcal O_F^\times .
$$

Every function under discussion is a finite sum of such unit isotypes, by uniform smoothness and HY Corollary 4.11.2. Since $H$ is semisimple, almost compact support (HY (3.3.1)) says exactly that $b_n\in V=C_c^\infty(H(F)//K)$ for every $n$.

For each standard parabolic and each unitary unramified orbit of discrete series of its Levi for $H$, take a representative and bases for the $K$-fixed vectors and covectors of normalized induction, in the compact model. By HY (2.7.1), p. 12, only finitely many such families have nonzero invariant spaces. Let $W$ be the finite sum of the matrices of Laurent polynomial rings in each family's unramified variables $x$, viewed as a complex vector space. Use all the families, without quotienting by intertwining relations. The transform $\mathcal T:V\to W$ taking these matrix entries is injective by HY Theorem 2.4. Its entries for compactly supported functions are regular by the compact model, as recalled after HY Theorem 3.8.

Let $Z$ be the value on $\varpi$ of the unramified twist of the central character extending $\omega$ trivially on $\varpi$. Set $R=\mathbb C[Z,Z^{-1}]$. On each family let $D(x,Z)$ be the inverse $L$-factor at $1/2$ for the full Levi, using this central character. Treat $D$ as a diagonal scalar operator, one scalar per family. By HY §2.10 and the degree-one grading, $D$ is polynomial in $Z$ with constant term one and Laurent coefficients in $x$. It has no zero for unitary $x$ and $|Z|\le1$ since the parameters are tempered. In particular it is formally invertible at $Z=0$.

We claim that the image of the shifted space at this level in $W\otimes_\mathbb C R$ is exactly

$$
\tag{3}
A=\left\{P\in W\otimes_\mathbb C R:
  D^{-1}P\in(\mathcal T V)((Z))\right\}.
$$

The notation on the right means a Laurent series with a lower bound on the exponents and every coefficient in $\mathcal T V$. The correspondence is $D^{-1}P=\sum_n (\mathcal T b_n)Z^n$.

Indeed the forward direction follows from HY Definition 3.1 (the polynomial numerator), (3.2.2)–(3.2.3) (the central Fourier coefficients), and (3.3.1) (compact support on each shell). The Taylor expansion of $D^{-1}$ at zero is valid on the unit circle, so only finitely many negative exponents occur. The coefficient identities on the unitary $x$-torus are identities of Laurent polynomials.

Conversely take $P$ as in (3) and choose the unique compactly supported $b_n$ lifting each coefficient. The partial sums on the unitary tori are transforms of finite shell sums on $H(F)\times F^\times$, extended by zero on the other unit types. They converge with all derivatives to $D^{-1}P$ there. In fact compactness of the finitely many tori gives a uniform pole-free neighborhood in $x$ with $|Z|\le1+\epsilon$ for some $\epsilon>0$. Cauchy estimates give exponential coefficient decay, also after any fixed number of derivatives. Therefore the limit satisfies all Plancherel compatibility conditions, being a smooth limit on the fixed finite set of families of the compatible partial sums. HY §2.7 and Theorem 2.4 give an inverse in Harish-Chandra space. By (3.2.2) and injectivity its shells are exactly $b_n$, so it lies in $C^\infty_{\rm ac}$. Its transform meets Definition 3.1 by construction. This proves (3). This argument uses compatibility of every individual shell, avoiding any assumption that an arbitrary polynomial section lifts to a compactly supported function.

The submodule $A$ is **saturated** over $R$. If $0\ne c\in R$ and $cP\in A$ for $P\in W\otimes R$, then $D^{-1}P=c^{-1}D^{-1}(cP)$ has coefficients in $\mathcal T V$ because $c$ is invertible in $\mathbb C((Z))$. Hence $P\in A$. In particular the quotient by $A$ is torsion-free and thus flat over the principal ideal domain $R$.

## 2. The tensor calculation

Take the product level $K_1\times K_2$ and the same $\omega$ on all three groups. Write $B_i=W_i\otimes_\mathbb C R$ and $A_i\subset B_i$ for (3) on the factors. Compactly supported bi-invariant functions on $H_1\times H_2$ are $V_1\otimes_\mathbb C V_2$ by the double coset bases. By the product rules the family spaces, the transforms and the denominator for the product group are, respectively,

$$
W_1\otimes_\mathbb C W_2,\qquad
\mathcal T_1\otimes_\mathbb C\mathcal T_2,\qquad
D_1(x_1,Z)D_2(x_2,Z).
$$

Thus the product numerator module $A$ lies in $B_1\otimes_R B_2$. It contains $A_1\otimes_R A_2$ by multiplying the two series in (3). For the reverse inclusion take $P\in A$. Then

$$
D_1^{-1} P = D_2\big((D_1D_2)^{-1}P\big)
\ \in\ \big(\mathcal T_1 V_1\otimes_\mathbb C W_2\big)((Z)).
$$

Indeed $D_2$ is polynomial in $Z$ and acts only on the second factor. Extracting coordinates in any complex basis of $W_2$ now shows that $P\in A_1\otimes_R B_2$, since each such coordinate is a Laurent polynomial in $Z$ with coefficients in $W_1$ and satisfies (3) for factor one. Symmetrically $P\in B_1\otimes_R A_2$. Within $B_1\otimes_R B_2$,

$$
(A_1\otimes_R B_2)\cap(B_1\otimes_R A_2)=A_1\otimes_R A_2 .
$$

To see this, map $A_1\otimes_R B_2$ to $B_1\otimes_R(B_2/A_2)$. The intermediate map $A_1\otimes_R(B_2/A_2)\to B_1\otimes_R(B_2/A_2)$ is injective by flatness of $B_2/A_2$. The asserted kernel follows from right exactness of tensor product. All inclusions into the ambient module are valid by flatness of free modules and their torsion-free submodules over $R$.

This proves $A=A_1\otimes_R A_2$. On shells, multiplying two series is precisely (2) since the unit integral is normalized to one for matching unit types and is zero for different types. The sum for each output shell is finite by the lower bounds in (3). Removing the shift and taking the union over levels proves the claim.

## 3. Descent of locality

For this step use the monoid construction of HY §7, p. 56. The map $p$ extends to a morphism $X_{\rho_1}\times X_{\rho_2}\to X_\rho$. Here is the verification using that construction. On torus cocharacters the map sends $(\lambda_1,n_1,\lambda_2,n_2)$ to $(\lambda_1,\lambda_2,n_1+n_2)$. The cone of the target is the image of the product cone, because its generating weights are the union of the generating weights of the two factors placed in separate semisimple coordinates. Thus any allowed dominant weight $(\tau_1,\tau_2,c)$ of the target restricts to allowed dominant weights $(\tau_i,c)$ on the factors. The corresponding matrix entries pull back to products of entries that extend on the factor monoids. To justify this for any finite list of allowed dominant weights, include them in the defining list of HY (7.0.1) on each factor and use the independence of the normalization from the generating list. Hence the composite with the target embedding before normalization extends to the source product. Its image lies in the target closure by density. The morphism is dominant, and it lifts to the normalization since the source product is normal (the split monoids in this construction are geometrically normal). These algebraic facts may equivalently be taken as an explicit extension hypothesis.

Let $h$ be locally constant on $X_\rho(F)$. By HY Corollary 7.1.1 the two input supports of (2) have compact closures in the factor monoids. On the product of these compact sets the locally constant pullback $h\circ p$ is a finite linear combination of indicators of compact open rectangles. Indeed the factor spaces have compact open bases, so one can take a finite rectangular cover by regions of constancy and refine both projections into disjoint compact open pieces. Multiplying (2) by $h$ therefore gives a finite sum of convolutions, each with its inputs multiplied by locally constant functions on their respective monoids. Factor locality and (2) prove the assertion.

The single shared central coordinate is important for the flatness argument. For a more general common center, saturation alone need not give flatness. For a representation coupling the simple factors, the denominator need not factor in the stated manner.
