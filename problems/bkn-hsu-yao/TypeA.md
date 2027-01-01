# The Jacquet condition for split groups of type A

**Model ID:** GPT-6 (exact ID unavailable)

This written argument concerns the exposed-face condition (J) in the [Jacquet comparison](Jacquet.md) and the residual quotient condition (Q) in the [asymptotics argument](Asymptotics.md). It is conditional on the same general linear representation-theoretic inputs, with an explicit convention for parameters on other groups. It is not a Lean formalization.

## What follows from the axioms alone

The tempered axioms (LLC1)–(LLC6) in [Hsu–Yao v2](https://arxiv.org/pdf/2607.28507v2), §2.9, with (LLC5) restricted to representations trivial on the Weil group, do not imply (J). To see the logical issue, take
$$
 G=\mathrm{SL}_2\times\mathbb G_m,\quad
 \nu=z,\quad \rho=\operatorname{Sym}^2(\mathrm{std})\otimes\widehat z .
$$
The even symmetric power descends to the dual adjoint factor. Start with the usual parameters, and for $\mathrm{St}_{\mathrm{SL}_2}\boxtimes\xi$ replace the adjoint parameter by the trivial parameter, keeping the parameter of $\xi$. Do this for all unitary characters $\xi$ and their unramified twists. This change preserves temperedness detection, unramified equivariance and the corrected contragredient rule. It leaves the torus and general linear correspondences intact. No such unitary discrete series occurs in normalized induction from a unitary character of the torus, by the rank-one Jacquet calculation and the geometric lemma. Thus (LLC6) is unchanged.

Use upper $P=B$, $M=T$, write the torus as $(\operatorname{diag}(s,s^{-1}),z)$ and take $b=sz$. The face $R$ has weight $(-1,1)$. The normalized lower Jacquet module of the Steinberg representation has character $|s|^{-1}$. Indeed apply the normalized lower Jacquet functor to the sequence with trivial subrepresentation and Steinberg quotient in the unnormalized upper induction of the trivial character. The two Jacquet constituents of the induction are $|s|^{\pm1}$ and the trivial subrepresentation contributes $|s|$. For $Q=G$ and test $\mathrm{St}\boxtimes\xi$ with $\xi$ unramified unitary, put $X=\xi(\varpi)$. The modified full inverse factor is $(1-Xt)^3$, whereas the Jacquet character requires $1-q^{-1}Xt$. Distinct torus characters are linearly independent, so no alternative sum in (J) removes this obstruction.

This example only concerns logical dependence on §2.9. It does not use the actual Steinberg parameter, does not impose (LLC7), and gives no counterexample to locality for the usual correspondence.

## Extension of (J)

Let $F$ be a finite extension of $\mathbb Q_p$. Suppose $G$ is split connected reductive, all its simple root systems of type A. Include split tori. Use a strictly dominant exposing character between distinct Levi blocks as in the Jacquet note, or the opposite convention there with both orientations reversed. We prove (J) for all unitary discrete inducing data, for the projected general linear parameters specified below. We use the segment, geometric lemma and general linear parameter inputs in the Jacquet note, including the agreement of the determinant of a parameter with the central character. We also use the usual root datum description of split reductive groups and duality for split tori.

### Two group maps

There are split groups and maps
$$
 G\ \xleftarrow{\ p\ } E\ \hookrightarrow\ \widetilde G
$$
where $\ker p=T_0$ is a central split torus, $p$ is surjective, $\widetilde G$ is a product of general linear groups and split tori, and $E$ contains the derived group of $\widetilde G$. To construct them let $S=\prod_i\mathrm{SL}_{n_i}$ be the simply connected cover of the derived group and $Z=Z(G)^\circ$. Let $K_0$ be the finite central kernel of $S\times Z\to G$. Embed $S\times Z$ in $G_*=(\prod_i\mathrm{GL}_{n_i})\times Z$, and take $T_0=Z(G_*)$. Then
$$
 E=((S\times Z)\times T_0)/\{(k,k^{-1}):k\in K_0\},
 \qquad \widetilde G=G_*\times (T_0/K_0),
 \qquad [x,t]\longmapsto(xt,t\bmod K_0).
$$
Projection to the image of $x$ gives $p$. The embedding has image the kernel of $(g,\bar t)\mapsto g t^{-1}\bmod(S\times Z)$, where the formula is independent of the lift of $\bar t$. All the quotient tori are split. These maps induce the corresponding maps on every Levi. On $F$-points $p$ is onto by Hilbert 90, also for each Levi. The unipotent radicals on all three groups are identified, with equal moduli on corresponding elements.

Write $L,E_L,\widetilde L$ for corresponding Levis. Induction from $\widetilde L$ restricts to induction from $E_L$ of the restriction. Indeed $\widetilde G(F)=\widetilde Q(F)E(F)$ because the derived group together with the diagonal torus generates $\widetilde G(F)$. Restrict the induced functions and use their transformation rule for the inverse. The same holds inside Levis. Induction commutes with inflation along $p$, and Jacquet quotients commute with these restrictions and inflations since the radicals agree.

### Lifting and projecting discrete data

A unitary discrete series $\sigma$ of $L(F)$ inflates to one on $E_L(F)$ and occurs in the restriction of a unitary discrete series $\widetilde\sigma$ of $\widetilde L(F)$. Conversely a unitary discrete series upstairs restricts to a finite direct sum of unitary discrete series on $E_L(F)$. Here discrete always means modulo center.

For details, put $V=\widetilde L(F)$, $U=E_L(F)$, $Z_V=Z(\widetilde L)(F)$ and $C=UZ_V$. This is a normal subgroup of finite index in $V$, since it contains the derived group and center and $F^\times/(F^\times)^n$ is finite. Also $Z(U)=U\cap Z_V$. A unitary central character on this intersection extends to a smooth unitary character of $Z_V$. Quotient by a compact open subgroup whose intersection lies in the kernel, and use divisibility of the circle group. This extends any unitary discrete series of $U$ to $C$. Induce to $V$ across the finite index. The restriction to $C$ is the finite direct sum of conjugates of the extension. An irreducible subrepresentation exists by finite length and contains the original $U$-type upon restriction by conjugating inside $V$. It is unitary and discrete because the induced inner product is invariant and each coefficient on the finitely many cosets is a sum of translated square-integrable coefficients modulo center.

Conversely an irreducible representation of $V$ is finitely generated over $C$ by translates of a cyclic vector. Take an irreducible $C$-quotient and the maps to all its conjugates. Their common kernel is zero by irreducibility over $V$, proving finite semisimplicity over $C$. Restriction from $C$ to $U$ preserves irreducibility of these summands since $Z_V$ acts by scalars. For discrete series the restrictions are discrete by $U/Z(U)=C/Z_V$, open of finite index in $V/Z_V$. Inflation or descent along $p$ preserves discreteness since the groups modulo their centers identify. Here an element central modulo $T_0$ was already central, as seen either from the roots or from the connected group and its commutator with that element landing in the finite intersection of $T_0$ with the derived group.

Use the parameter of $\widetilde\sigma$ and its image under
$$
 \widehat{\widetilde L}\longrightarrow\widehat{E_L}
 \longleftarrow\widehat L .
$$
The first map is a central quotient and the second identifies $\widehat L$ with the kernel of $\widehat{E_L}\to\widehat T_0$. The image is in that kernel since $T_0(F)$ acts trivially on $\widetilde\sigma$ and the torus projection on parameters is the restriction of the central character, by the determinant rule. The resulting parameter in $\widehat L$ is the convention used here. The same rule applies to further Levi subgroups and unramified shifts. This is an explicit input if the correspondence is specified independently.

This projection is independent of the lift. If two lifts share a constituent on $U$, first twist one by a unitary character of $V/U$ so their central characters agree. This is possible by extending the character from $C/U$ of finite index. Then their restrictions share a constituent on $C$, so the nonzero space of $C$-intertwiners admits an eigenvector for the finite abelian group $V/C$. Thus the lifts differ by a character of $V/U$. Here $V/U=(\widetilde L/E_L)(F)$. The quotient map factors through the surjective block determinant map and a quotient of split tori with connected kernel $E_L/\widetilde L_{\rm der}$. Thus the characters used here come from this quotient torus. Such twists disappear in $\widehat{E_L}$ by general linear twist compatibility and split torus duality. Conjugacy inside $\widehat{E_L}$ gives conjugacy inside $\widehat L$ since the latter contains the derived subgroup of the former.

### Generic separation and the nilpotent

Lift the inducing datum for $\Pi_\chi$ by this procedure. The unitary unramified twist $\chi$ inflates and extends to a unitary unramified twist $\widetilde\chi$ of $\widetilde L(F)$. Indeed the valuation lattice of $E_L$ injects into that of $\widetilde L$ because the rational character spaces restrict surjectively after tensoring with $\mathbb Q$ and the valuation lattices are torsion-free. Extend the character on this subgroup by divisibility. Thus the inflated $\Pi_\chi$ is a direct summand of the restricted general linear induction. The same holds for their normalized Jacquet modules.

The generic separation argument of the Jacquet note applies upstairs even with the constraint that the twists come from downstairs. For two different distributions within a single ambient general linear factor, choose a row with nonzero difference vector $(d_a)_a$ in the assigned sizes from its columns $a$. Then $\sum_a d_a=0$. The ratio of the variable parts of the row central scalars evaluates $\widetilde\chi$ on the cocharacter with determinant valuations $d_a$ in the columns, realized using one diagonal entry per column and zero elsewhere. This cocharacter lies in the ambient special linear factor, hence in $E_L$. Its projection has nonzero valuation class in $L$. Indeed a class killed by projection to $L$ would be in the rational span of the cocharacters of $T_0$ modulo the coroots of the columns. Their vectors of determinant valuations in this ambient factor are proportional to the vector of column sizes, which has nonzero sum. Thus the ratio is a nonconstant monomial in $\chi$, independent of the lift. Finitely many proper exceptional sets suffice. We separate layers *before* restriction.

Each resulting layer upstairs is an induction of unitary discrete data with unramified shifts. Restrict to the corresponding Levi in $E$ and decompose its inducing data by the restriction statement above. The whole layer is trivial on $T_0(F)$, since this holds on the original general linear induction. Absorb the unitary part of each unramified shift into the discrete datum. Its positive real part and the new unitary datum must separately be trivial on $T_0(F)$. They descend, the positive shift remaining unramified by the split character spaces over $\mathbb R$. Thus every Jacquet coefficient downstairs is a finite sum of coefficients of the descended inductions. A smooth functional on a summand may be extended using its equivariant projection.

In the general linear parameters of a layer and the original datum, arrange the diagonal blocks in the same order as in the Jacquet note. The Weil actions agree and the difference of nilpotents consists of the arrows across segment cuts. Project both to $\widehat E$. They lie in $\widehat G$ by the parameter convention, hence the Weil actions agree there as well. The crossing arrows are sums of root vectors in the derived Lie algebra, identified under the central maps. For the lower Jacquet functor every crossing arrow goes from an earlier target row to a later one. Its degree under $b^\vee$ is strictly negative. This argument uses only the pairing with the corresponding coroot, so it needs no extension of $\rho$ to a larger dual group. As in the Jacquet note the deleted arrows therefore kill the degree-zero space $R$. The inertia-invariant kernel for the layer on $R$ embeds in the full inertia-invariant kernel for $\rho$ with its Frobenius action. This is the divisibility in (J), for every such layer, including when $\rho$ couples distinct factors.

## The residual quotient (Q) in the same setting

We now use the compact support input and the fixed-central-character interpolation argument of §4 of the asymptotics note. All groups and tori in the preceding construction remain split. Write $H\subset G$ for the connected normal subgroup with torus cocharacter space spanned by the weight cone, and $D=G/H$. Put $H_E=p^{-1}H$, which is connected since $T_0$ and $H$ are. The subgroup $H_E$ is normal even in $\widetilde G$, since the derived group of $\widetilde G$ lies in $E$ and conjugation by its center is trivial. Thus $D=E/H_E$ embeds as a closed subgroup of $\widetilde D=\widetilde G/H_E$.

Write $A$ for the special linear factors contained in $H_E$ and $B$ for the other factors of $\widetilde G$, including the torus factors viewed as $\mathrm{GL}_1$. As in §4 of the asymptotics note, after taking determinants on $A$ we have
$$
 \widetilde D=((\mathbb G_m)^A\times \widetilde G_B)/H',
 \qquad H'\subset (\mathbb G_m)^A\times Z(\widetilde G_B)
$$
with $H'$ the image of $H_E$, a split torus. Extend the multiplier on the compact image of the support in $D(F)$ to a locally constant function on $\widetilde D(F)$ using finitely many compact open sets. The chart and finite Fourier argument of that section applies on this compact set. Consequently it suffices on lifts $g\in E(F)$ to use the multiplier
$$
 \eta_A(\det g_A)H_B(g_B),
 \qquad H_B(zg_B)=\eta_B(z)H_B(g_B)
$$
where $(\eta_A,\eta_B)$ is unitary and trivial on $H'(F)$. The image of the lifted support modulo center in the $B$ factors lies in a compact set since it factors through the compact set in $D(F)$.

Fix a unitary member of a test family downstairs. Its coefficients inflated to $E(F)$ are restrictions of coefficients of the lifted general linear induction by the direct summand established above. To see smoothness of the lifted functional, extend it by an equivariant projection over $E(F)$. It is fixed by a small open subgroup there and also by a small open subgroup of $Z(\widetilde G)(F)$ since the center acts by scalars. The product contains an open subgroup of $\widetilde G(F)$, as the multiplication map on these two groups has surjective differential over $F$. For the lifted induction, apply the same interpolation argument to the $B$ factors and twist the $A$ factors by $\eta_A$ through their determinants. On the lifted support we obtain a finite sum of coefficients of general linear inductions from unitary discrete data. The new $B$ central characters are the old ones multiplied by $\eta_B$. Every term remains trivial on $T_0(F)$ since its image lies in $H'(F)$. Restricting to $E(F)$ and descending to $G(F)$ expresses the product on the original support as a finite sum of coefficients of unitary tests downstairs.

To check the factors, extend $\rho$ to $\widehat E$ and then pull it back to $\widehat{\widetilde G}$. Such an extension exists. The product of $\widehat G$ and $Z(\widehat E)^\circ$ generates $\widehat E$. On each isotypic component for $\widehat G$, extend the scalar character of their intersection to this connected torus using the character lattice of a diagonalizable subgroup. The actions agree on the intersection. The Weil action commutes with each extension since it preserves the isotypic components. Every weight of the resulting representation upstairs is a cocharacter of the torus of $E$ projecting to a weight of $\rho$ on $G$. It thus lies in $H_E$, and its image after taking determinants on $A$ lies in $H'$. In particular its coordinates on each member of $B$ are constant across the diagonal. The representation factors through the determinants there. The parameter change on $A$ is the scalar twist by $\eta_A$, and on the determinants of $B$ it is multiplication by $\eta_B$. Explicitly the exponents of the projected weight are $\sum_j\lambda_{ij}$ on $A$ and $k_i$ for the constant tuple $(k_i,\ldots,k_i)$ on $B$. The central character on a $B$ factor thus contributes $\eta_{B,i}^{k_i}$. On every weight their combined change is trivial by the preceding description of $H'$. The nilpotents on $B$ disappear under determinant, and the nilpotents on $A$ are unchanged. Hence the projected parameters composed with $\rho$ give the same inverse factor in the common degree variable downstairs. No extension of the grading character to $\widetilde G$ is necessary.

Since the coefficient identity holds on the entire support, it holds on each degree shell. Apply the shell comparison and Baire argument of the Jacquet note on $G$ to obtain (S2). The other conditions follow from the compact support bound, uniform smoothness and domination. This proves (Q). The same two group maps and parameter convention work on all Levi subgroups, so these verifications of (J) and (Q) apply recursively to the face representations. The conclusion about locality still requires the analytic and geometric inputs in the asymptotics note.

## Scope

The comparisons use the projected discrete parameters described here. The argument does not assert that the tempered axioms characterize that assignment. The representation-theoretic inputs for general linear groups are those of the Jacquet and asymptotics notes. The root datum facts, the split torus correspondence and the finite-index representation arguments use characteristic zero for the fields in the stated range. The HY version referenced is arXiv:2607.28507v2, PDF SHA-256 `fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17`.
