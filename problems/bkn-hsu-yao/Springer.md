# A geometric determinant identity for the Borel comparison

**Model ID:** GPT-6 (exact ID unavailable)

[Rank-one Levi step](HeckeRankOne.md) · [Coupled factors](Coupled.md) · [Regular ray in type G₂](G2regular.md)

The goal is the localized pairing in §5 of the paper, with the anti-dominant convention there. This note verifies the algebra-valued test in §6 for the unramified principal block, including nonsemisimple Jacquet modules in arbitrary split type, under the explicit Kazhdan–Lusztig geometric realization below. Its input concerns the ordinary representation, independently of the representation $\rho$ defining the Schwartz space. It requires no semisimplicity assumption on its torus Jacquet module.

## 1. Scope and conventions

Assume $G$ split over a non-Archimedean local field, let $B=TU$ be the chosen positive Borel, and take $M=T$ in §5. Let $\rho$ be algebraic on $\widehat G$ with trivial Weil action and with the grading (G). Set
$$
 R=\rho_{b=0}
$$
for an anti-dominant $b$ with strict inequalities on all simple coroots and nonnegative on the weights of $\rho$. Write $\gamma$ for the weights of $R$ with multiplicities, viewed as cocharacters of $T$. In each simple summand of $\rho$, every weight is the highest weight minus a nonnegative sum of positive roots of $\widehat G$. Hence $R$ is exactly the sum of the highest lines of those summands whose highest weight has degree zero.

Let $\pi$ be an irreducible tempered Iwahori-spherical test. We use the following specific external inputs, stated to fix the conventions.

* In the unramified principal block the normalized Borel Jacquet module identifies as a lattice module with $\pi^I$ under the Bernstein lattice action $\Theta_\mu$, normalized by $\Theta_\mu=q^{-\ell(t_\mu)/2}1_{I t_\mu I}$ for dominant $\mu$, with $t_\mu=\mu(\varpi)$ and $\operatorname{vol}(I)=1$. In particular $T(\mathcal O)$ acts trivially. This is the Iwahori–Jacquet comparison. The normalization follows by summing the right $I$-cosets in $It_\mu I$ and projecting to $U$-coinvariants. There are $\delta_B(t_\mu)^{-1}$ such cosets with representatives $u t_\mu$, $u\in U$. Compare Haines–Kottwitz–Prasad, Remark 1.7.2 and (1.15.2).
* Use the geometric standard-module description of the Iwahori block with its unramified parameters. In the line-bundle convention below take a semisimple $s$ and a nilpotent $N$ with $\operatorname{Ad}(s)N=qN$. The full inverse factor is
$$
 D(t)=\det\!\left(1-t\rho(s^{-1})\ \big|\ \ker d\rho(N)\right).
$$
The geometric Frobenius has norm $q^{-1}$. With this choice the geometric Frobenius operator is $s^{-1}$. The lattice module of $\pi^I$ is a subquotient of the geometric standard space on
$$
 Y=\{\text{Borels }B'\text{ of }\widehat G:\ s\in B',\ N\in\operatorname{Lie}B'\}.
$$
Use complexified coherent $K$-theory of this reduced fixed Springer fiber or its homological realization. For $\mu\in X^*(\widehat T)$ the lattice element $\Theta_\mu$ acts by tensor with the line bundle of fiber character $-\mu$ at the positive Borel, with the scalar action of $s$ on the line included. Equivalently in homology this is cap product with its Chern character times its $s$-eigenvalue on the component. In particular if $L_\gamma$ is the highest line subbundle of an algebraic representation of highest weight $\gamma$, the operator is the class of $L_\gamma^\vee$ with its $s$-eigenvalue. One must pair the inverse Frobenius and dual-line conventions consistently.

The needed input is the indicated geometric realization of the test with its parameter. The lattice statement is independent of the rest of the Hecke action. Compare the references in §4 below. Agreement of an independently specified correspondence with this parameter convention is an additional hypothesis.

### The lattice comparison

For completeness, the coset argument also proves injectivity of the Jacquet projection $j$ on $I$-fixed vectors of any smooth module. If $j(v)=0$, express $v$ as a finite sum of $U$-differences. For sufficiently deep dominant $\mu$ all the unipotent elements in this expression lie in $t_\mu^{-1}(U\cap I)t_\mu$. Averaging over this group kills $v$. By the same coset formula $\Theta_\mu v$ is a nonzero multiple of $t_\mu$ acting on that average. The invertibility of $\Theta_\mu$ forces $v=0$.

For the irreducible $\pi$ the torus Jacquet module has finite length by the standard Jacquet-module theorem. Its unit-fixed summand is nonzero by injectivity and splits off by compact averaging. It therefore has an unramified character quotient. Normalized Frobenius reciprocity embeds $\pi$ in the corresponding unramified principal series $\mathcal P$. On $\mathcal P$ the injection is bijective by the Iwahori Bruhat basis and the geometric lemma, both dimensions being the order of the Weyl group. Lift the image of any Jacquet vector of $\pi$ uniquely to $\mathcal P^I$. Its image in $(\mathcal P/\pi)^I$ has zero Jacquet projection and is therefore zero by the same injectivity. Exactness of Jacquet modules now proves surjectivity for $\pi$.

### Signs and the choice of geometric parameter

The complex positive Borel and the bundle of fiber character $-\mu$ are as in Douglass–Röhrle, §1.1 and p. 7. Their dilation is $z^{-2}$, giving $\operatorname{Ad}(s)N=qN$ at $(s,\sqrt q)$. The actual fiber at $gB$ has $s$-scalar $\mu(g^{-1}sg)^{-1}$ on taking the torus quotient. In Dawydiak §2.4 the character in the scalar is the fiber character, hence $-\mu$ for the positive reference Borel, or $-w_0\mu$ for the opposite reference Borel in the same torus coordinates. The line and its scalar are both dualized. For $\mathrm{GL}_2$ Steinberg, $s=\operatorname{diag}(q^{1/2},q^{-1/2})$, $N=e_{12}$ and $\mu=(1,0)$ give $q^{-1/2}$, agreeing with the dominant normalized Jacquet character.

For existence of a geometric lattice subquotient beyond simply connected complex derived group one can use the central isogeny
$$
 \widehat G_{\mathrm{der}}^{\mathrm{sc}}\times Z(\widehat G)^\circ\longrightarrow\widehat G .
$$
For the character lattices $X\subset\widetilde X$ the equal-parameter Bernstein presentations give an inclusion of Hecke algebras. The larger algebra is free as a right module over the smaller on $\Theta_r$ for representatives of $\widetilde X/X$, by the $\Theta_\lambda T_w$ basis. Induce the simple Hecke module to the larger algebra and take a simple quotient of this finite-dimensional induction. Reciprocity embeds the original simple module in its restriction. Use the geometric realization upstairs and project $(s,N)$ along the isogeny. The flag varieties, fixed Springer fibers and lines indexed by $X$ identify. This constructs a geometric pair subject to the standard-module theorem upstairs. Matching the given local factor is a separate input.

## 2. Determinant divisibility, with the nilpotents retained

Write $W$ for the space of $\rho$ and $K_N=\ker d\rho(N)$. It is stable under $s$ by the displayed scaling relation. For each selected simple summand the line $L_\gamma$ on $Y$ has fiber the highest line relative to the varying Borel $B'$. This is an algebraic subbundle of the constant summand bundle, obtained by restriction from the flag variety. The nilpotent $N$ is in the unipotent radical Lie algebra of every such $B'$, since its projection to the torus is zero. It therefore kills the highest line. We have an exact sequence of vector bundles
$$
 0\longrightarrow \bigoplus_\gamma L_\gamma
 \longrightarrow K_N\otimes\mathcal O_Y
 \longrightarrow Q\longrightarrow0 .
$$
The sum includes repeated summands separately. Its rank is constant, so the quotient is locally free. All arrows intertwine the action of $s$, which fixes the base pointwise.

For a vector bundle $E$ with a semisimple lift of this action, let $[E]_s=\sum_z z[E_z]$ in the complexified ring of vector bundles, using its eigenbundles. Here all eigenvalues come from constant finite-dimensional spaces and their duals. Splitting into eigenbundles is regular by polynomial projectors in $s$. This construction preserves sums, exact sequences and tensor products. Write
$$
 \Lambda_{-t}(E)_s=\sum_{j\ge0}(-t)^j[\wedge^j E]_s .
$$
It is multiplicative in exact sequences by the exterior-power filtration. Applying it to the **dual** sequence gives the identity
$$
 D(t)\,1=\Lambda_{-t}(Q^\vee)_s
              \prod_\gamma (1-t[L_\gamma^\vee]_s).
 \tag{1}
$$
Indeed $s$ acts on $K_N^\vee$ by the dual of its inverse on $K_N$. The operator $1$ here is the class of the trivial line.

The ring of vector bundles acts on the coherent $K$-group, without any need for smoothness of $Y$. In the homological model apply Chern character and cap product. Thus (1) gives a polynomial operator quotient for
$$
 D(t)\left(\prod_\gamma(1-t\Theta_\gamma)\right)^{-1}.
 \tag{2}
$$
The quotient bound is $\dim K_N-\dim R$ when $Y$ is nonempty. To pass to a subquotient one need not assume the complementary bundle acts on that subquotient. Expand (2) formally at $t=0$. Each coefficient lies in the unital algebra generated by the indicated lattice operators, and all coefficients beyond the bound are zero on the whole space. They remain zero on every lattice subquotient. In particular (2) is a polynomial **in the image of the lattice algebra** on $r_B\pi$.

This is stronger than testing the eigencharacters individually. On a generalized eigenspace with character $\xi$, each factor in (2) is $1-t\,\xi(\gamma(\varpi))V(\gamma(\varpi))$ in the notation of §6. The geometric identity accounts for all the excess multiplicities there. Jordan blocks transverse to a given weight cause no spurious pole. In the $G_2$ example of the separate obstruction note no diagonalizability of the lattice is needed.

## 3. Pairing with the face function

For $R=0$ the compact support case suffices. For $R\ne0$, use the shell lower bound and compact shell closures for $p\in\mathcal S_R(T)$ from §5 of the paper. With $V=r_B\pi$, let $A$ be the commutative algebra generated by the image of $T(F)$ in $\operatorname{End}(V)$. The representation gives an unramified $A^\times$-valued character. Applying the shell identities from (S2) for $p$ in the Laurent ring of the unramified torus to this character gives
$$
 \prod_\gamma(1-t\Theta_\gamma)
 \sum_j t^j\int_{d(x)=j}p(x)\,(r_B\pi)(x)\,dx
 \ \in A[t,t^{-1}].
$$
All weights are retained here since both the parameter and $\rho$ are unramified. Multiplying by (2) and taking any matrix entry gives exactly the scalar Laurent finiteness with $D(t)$ required in the localized integral. The same argument applies to a unitary induced test that is a finite direct sum of such tempered representations with common full inverse factor. Unitary finite-length induction splits, and a common parameter for the factor is precisely the tempered induction compatibility used in the paper.

The proof does not require the original Schwartz function to be spherical. Its restriction concerns the spectral test. For arbitrary split groups this verifies the Borel step for the specified block. It does not settle the other blocks or all proper Levi steps. In particular replacing $T$ by a Levi with nontrivial surviving nilpotent action on $R$ requires further work. At a partial flag the whole subspace $R$ need not be killed by $N$, so the exact sequence in §2 would fail for that subspace. Pointwise comparisons of kernels on different nilpotent strata do not give (1) over their union.

## 4. Source conventions and status

The proof of (1) and its passage to subquotients are direct arguments. The geometric standard-module theorem and Iwahori–Jacquet comparison are external inputs. This is a mathematical note and contains no Lean formalization.

* T. Haines, R. Kottwitz and A. Prasad, [Iwahori-Hecke algebras](https://arxiv.org/pdf/math/0309168v3), §§1.6–1.7, 1.15. The checked PDF has SHA-256 f3469311d014d1b06420dd0ab5aae0b90570f5521cc9d57a1abbc21014568c1d.
* D. Kazhdan and G. Lusztig, [Proof of the Deligne–Langlands conjecture for Hecke algebras](https://doi.org/10.1007/BF01389157), Invent. Math. 87 (1987), 153–215. See also N. Chriss and V. Ginzburg, *Representation Theory and Complex Geometry*, §§7.6 and 8.2. These are the standard-module references. The comparisons below specify the portions of the convention checked in accessible texts.
* J. M. Douglass and G. Röhrle, [Equivariant K-theory of generalized Steinberg varieties](https://arxiv.org/pdf/1302.4530v2), (2.2), the definition of $L_\lambda$ before Lemma 2.2, and the formula for $\phi(\theta_\lambda)$ in §8.4, proof of Theorem 8.3, p. 26. This fixes the Bernstein relation and the negative fiber character with the positive Borel. Their geometric setting assumes simply connected derived group on the complex side. PDF SHA-256 399a422dd79d37205b97f407b7e05e4837b99800633eede9c99e03dfa460e43d.
* S. Dawydiak, [Standard modules of affine Hecke algebras](https://arxiv.org/pdf/2602.14953v2), §§2.3–2.4, reviews the fixed Springer fiber and the cap-product action including the scalar at the fixed point. Character symbols for homogeneous line bundles depend on the chosen Borel and associated-bundle convention. Here the actual fiber character is specified above. PDF SHA-256 3326c010abe3a677d1ba892f64385a9ee6c9acabc9e8fd767a267f70b7d07531.

