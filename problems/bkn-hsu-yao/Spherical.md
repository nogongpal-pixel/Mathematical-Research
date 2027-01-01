# Locality for bi-invariant functions and bi-invariant multipliers

**Model ID:** GPT-6 (exact ID unavailable)

This note concerns the spherical case of Conjecture 1.5 in Hsu and Yao, [*Schwartz spaces on L-monoids: non-Archimedean*](https://arxiv.org/pdf/2607.28507v2), abbreviated HY. It gives a mathematical argument with the indicated external inputs. It has not been checked by Lean.

## Statement

Suppose $F$ is a finite extension of $\mathbb Q_p$, $G$ is split connected reductive, $K=G(\mathcal O_F)$ is hyperspecial for a split model, and $\rho$ has trivial Weil action and satisfies HY (G). Use HY's space in §4.3 with the split-torus local factors. We use their compact support conclusion (Corollary 7.1.1) and spherical support criterion in the proof of Lemma 7.7, equation (7.1.1). Then
$$
 f\in\mathcal S_\rho(G(F))^{K\times K},\quad
 h\in C^\infty(X_\rho(F))^{K\times K}
 \quad\Longrightarrow\quad hf\in\mathcal S_\rho(G(F))^{K\times K}.
$$
Both invariances matter. The space of bi-invariant functions for one hyperspecial subgroup does not by itself detect arbitrary smooth types.

## 1. Satake coefficients

Fix the split torus $T$ and a Borel over the chosen split integral model, with positive roots $\Phi^+$, simple roots $\Delta$, Weyl group $W$ and half-sum of positive roots $\eta$. Write $\Lambda=X_*(T)$, $R=\mathbb C[\Lambda]$ and $x^\mu$ for its monomials. Let $L$ be the multiset of weights of $\rho$ on the dual torus. Write
$$
 d(\mu)=\langle\nu,\mu\rangle,\qquad
 C=\mathbb R_{\ge0}L,\qquad D=\prod_{\lambda\in L}(1-x^\lambda).
$$
Thus $d$ is $W$-invariant, zero on coroots and one on $L$. We use Laurent series bounded below in $d$ with finitely many monomials per degree. Rational expressions in roots of degree zero may first be handled over the fraction field of the degree-zero group ring, degree by degree.

Apply the ordinary normalized Satake transform to $f$ one degree at a time, calling the series $H$. These slices are finite on double cosets. Indeed, by compactness of the support closure in $X_\rho(F)$, the dominant $\mu$ with $f(\mu(\varpi))\ne0$ have all pairings with a finite generating set of $C^\vee$ bounded below. This follows by restricting to the torus closure in HY §7. The degree is bounded below and each degree slice is bounded since $d$ is strictly positive on $C\setminus\{0\}$. More explicitly, each of $Nd\pm\beta$ belongs to $C^\vee$ for every fixed character $\beta$ and all sufficiently large $N$.

For a spherical function in HY's convergence class with this support property, (S2) translates to
$$
 DH\in R.
 \tag{1}
$$
In fact bi-invariance projects the compact-picture vectors onto their $K$-fixed spaces. Only unramified induction from the minimal torus contributes by the spherical criterion above, and the spherical lines have dimension one. Indeed, if any other component had such a vector, restrict the transform of $1_K$ to that component and put zero elsewhere. This gives a nonzero smooth invariant section whose restriction in (7.1.1) vanishes, contradicting injectivity. Use whole equivalence classes of inducing data here. The dimension of the fixed space is constant under unramified twisting by the compact picture. The normalized integral on those lines is the evaluation of $H$ at the unramified character by the Iwasawa formula, and the inverse local factor is $D$. The identifications hold on a positive convergence cone by HY §4.2 and Lemma 4.9. Fixing any unitary character in the unramified family and varying by $|\nu|^s$ for $\Re s$ large gives a convergent Laurent series in $q^{-s}$. Equality of these series for every unitary parameter identifies Laurent polynomial coefficients in each degree by character independence. Conversely a formal identity $DH=P\in R$ gives the meromorphic extension by grouping the absolutely convergent integral by degree and multiplying by the finite polynomial $D$.

Multiplication by $h$ preserves (S1) by boundedness on the support closure. It preserves the twisted Harish-Chandra bounds there by the same estimate, since both functions are bi-invariant and thus uniformly smooth on $G(F)$. Consequently it suffices to prove (1) for the resulting series.

Set $t=q^{-1}$. For $I\subseteq\Delta$, write $W_I$ for the standard parabolic Weyl subgroup and $W_I(t)=\sum_{w\in W_I}t^{\ell(w)}$. Define
$$
 A_I=\prod_{\alpha\in\Phi_I^+}\frac{1-tx^{-\alpha^\vee}}{1-x^{-\alpha^\vee}},
 \qquad A=A_\Delta,\qquad
 \mathcal M_I(B)=\sum_{w\in W_I}w(A_I B).
$$
Write $I_0(\mu)=\{\alpha\in I:\alpha(\mu)=0\}$. Haines, Kottwitz and Prasad, [*Iwahori-Hecke algebras*](https://arxiv.org/pdf/math/0309168v3), §§4.2–4.3 and Theorem 5.6.1, give
$$
 \mathrm{Sat}(1_{K\mu(\varpi)K})=
 q^{\eta(\mu)}\frac{\mathcal M_\Delta(x^\mu)}{W_{\Delta_0(\mu)}(t)}
 \qquad (\mu\text{ dominant}).
 \tag{2}
$$
Their integration order $u\mu(\varpi)$ gives $\delta_B^{-1/2}$, equivalent to HY's order $\mu(\varpi)u$ with $\delta_B^{1/2}$. The same formula applies in each split standard Levi with the same torus.

For a $W_I$-invariant Laurent polynomial $B$ we have the inversion formula
$$
 B=\mathcal M_I\left(\sum_{\mu\ I\text{-dominant}}
 \frac{[x^\mu](B/A_I)}{W_{I_0(\mu)}(t)}x^\mu\right),
 \tag{3}
$$
with only finitely many nonzero coefficients inside. In extracting coefficients expand in negative coroots. By the Satake isomorphism it suffices to consider $\mathcal M_I(x^\xi)/W_{I_0(\xi)}(t)$ for dominant $\xi$ relative to $I$. The expansion of $w(A_I)/A_I$ has factors
$$
 \frac{t-x^{-\alpha^\vee}}{1-tx^{-\alpha^\vee}}
 \quad(\alpha>0,\ w^{-1}\alpha<0\text{ in the subsystem}).
$$
Every nonconstant contribution has exponent $w\xi-\gamma$ where $\gamma$ is a nonzero nonnegative combination of these coroots. In a $W$-invariant positive definite inner product, $(w\xi,\gamma)\le0$, so $(w\xi-\gamma,\gamma)<0$. Such an exponent cannot be $I$-dominant. The constant terms contributing at a dominant exponent come precisely from $w$ fixing $\xi$, with sum $W_{I_0(\xi)}(t)$. This proves (3), also degree by degree.

Define $a_\mu=[x^\mu](H/A)$ for **all** $\mu$. It follows in particular that on the dominant chamber
$$
 a_\mu=q^{\eta(\mu)}f(\mu(\varpi)).
 \tag{4}
$$
For general $\mu$ the support of $a$ is contained in a finite union of translates of
$$
 C-\sum_{\alpha\in\Delta}\mathbb R_{\ge0}\alpha^\vee .
 \tag{5}
$$
Indeed expand $H=P/D$ by increasing degree and $1/A$ in negative coroots. The resulting expansion is coefficientwise finite since the degree bounds the number of weight factors and negative coroots form a pointed cone.

## 2. Slicing by characters

A slice $S$ specifies finitely many equations $\ell_i(\mu)=c_i$ with rational anti-dominant $\ell_i\in C^\vee$. Include the empty list. Set $\ell=\sum_i\ell_i$ and $J=\{\alpha\in\Delta:\ell(\alpha^\vee)=0\}$. Every $\ell_i$ is fixed by $W_J$. For $\alpha\notin J$ and sufficiently small positive rational $\epsilon$,
$$
 \ell+\epsilon\alpha\ \text{is anti-dominant and belongs to }C^\vee .
 \tag{6}
$$
Indeed it lies on the segment from $\ell$ to $s_\alpha\ell$, and the off-diagonal Cartan integers are nonpositive. Hence $\alpha(\mu)$ is bounded below on $S\cap\operatorname{supp}(a)$ by (5), since $\ell(\mu)$ is fixed. Fixing any additional such $\alpha(\mu)$ is again a slice, by adjoining the form in (6). This also works successively for several such roots, keeping all the earlier equations.

Write $[\,\cdot\,]_S$ for retention of monomials on the slice. Then
$$
 B_S=[ H A_J/A ]_S
 \quad\text{is }W_J\text{-invariant with } DB_S\in R .
 \tag{7}
$$
In detail, $A_J/A$ expands in negative coroots outside the subsystem of $J$, all strictly positive under $\ell$. The multiset of these coroots is $W_J$-stable. In $P/D$, the weights pair nonnegatively with each $\ell_i$. Once a monomial of $P$ is fixed, the slice bounds the multiplicities of every factor direction strictly positive under $\ell$. The only remaining geometric series are weight factors annihilated by all $\ell_i$, giving denominator dividing $D$. This proves (7) and shows $B_S$ has finite Laurent coefficients in each degree. Because all $J$-coroots are annihilated by the slice forms,
$$
 [x^\mu](B_S/A_J)=1_S(\mu)a_\mu .
 \tag{8}
$$

For $I\subseteq\Delta$ and $Z\subseteq\Delta\setminus I$, put
$$
 b_{I,Z}(\mu)=\frac{1_{\mu\ I\text{-dominant}}}
 {W_{Z\cup I_0(\mu)}(t)} .
$$
We prove that whenever $J\subseteq I$ and every $\alpha\in Z$ vanishes identically on $S$ and is orthogonal to $J$, then
$$
 D\,\mathcal M_\Delta\left(
 \sum_{\mu\in S}a_\mu b_{I,Z}(\mu)x^\mu\right)\in R .
 \tag{9}
$$
The sums have finite coefficients in each degree even before symmetrization, by (3) and (8) applied to the $J$-dominant part.

First take $I=J$. Since $W_Z$ commutes with $W_J$ and their simple roots are disjoint and orthogonal, $b_{J,Z}=b_{J,\varnothing}/W_Z(t)$. By (3) and (8), applying $\mathcal M_J$ to the inner sum gives $B_S/W_Z(t)$. Thus the full expression is
$$
 \frac{1}{W_Z(t)}
 \sum_{w\in W/W_J} w\big((A/A_J)D B_S\big).
$$
This is Laurent. Indeed, $DB_S$ is an invariant Laurent polynomial under $W_J$. By (3) it equals $\mathcal M_J(Q)$ for a Laurent polynomial $Q$. The sum is therefore $\mathcal M_\Delta(Q)$. For any Laurent $Q$ this is Laurent by the Weyl denominator argument. More explicitly, with $r$ half the sum of positive coroots, multiply by $x^r\prod_{\alpha>0}(1-x^{-\alpha^\vee})$. The numerator becomes an alternating Laurent polynomial on the coset $r+\Lambda$. Split it into alternants. Singular orbits vanish, and a regular dominant exponent $r+\lambda$ has $\lambda$ dominant in $\Lambda$ by integrality. Division by the Weyl denominator gives its Weyl character in $R$.

Now induct on $|I|$. If $I\ne J$, replace $b_{I,Z}$ by $b_{J,\varnothing}/W_Z(t)$. The replacement was just handled. The difference vanishes unless some $\alpha\in I\setminus J$ has $\alpha(\mu)\le0$. Use inclusion-exclusion over those inequalities. Each term specifies a nonempty set $E\subseteq I\setminus J$ of nonpositive pairings. On the support under study, there are only finitely many possible lists of those values by (6). For each list refine the slice to $S'$ fixing them. Its orthogonal system $J'$ lies in $J$ and is orthogonal to $E$, since each form $\ell+\epsilon\alpha$ for $\alpha\in E$ has been adjoined. The replacement restricted to $S'$ now uses the smaller system $I'=J$ and empty zero set, multiplied by $1/W_Z(t)$. The original term is zero if any fixed value is negative. Otherwise it uses
$$
 I'=I\setminus E,\qquad Z'=Z\cup E .
$$
These data satisfy the induction hypotheses for $S'$, and $|I'|<|I|$ in both occurrences. This proves (9).

Taking $I=\Delta$, $Z=\varnothing$, equations (2), (4), (9) give precisely (1) for $f$ cut down to a slice in the dominant chamber.

## 3. Obtaining the multipliers

Restrict $h$ to the closure of $T$ in $X_\rho$. By the split toric description in HY §7 this is the affine toric variety with coordinate monoid $C^\vee\cap X^*(T)$. Use finitely many generating characters to embed it in affine space. On the compact closure of the relevant points $\mu(\varpi)$, $h$ depends on the residues of these coordinates modulo a single sufficiently high power of $\varpi$, by local constancy and compactness. Each coordinate is $\varpi^{\xi(\mu)}$ and its valuation is bounded below there. Thus $h$ on those points is a finite linear combination of products of tests $\xi(\mu)=c$, using the complement of finitely many such tests for the residue zero.

It remains to treat a character $\xi$ which is not anti-dominant. Start with its anti-dominant orbit representative $\ell_0$. There is a sequence of simple reflections from $\ell_0$ to $\xi$, at each step adding a positive integer multiple of a simple root. To see this, start at $\xi$, reflect in a positive simple pairing until anti-dominant and reverse the sequence. Each forward step is a reflection in a strictly negative simple pairing. On the dominant chamber all added terms have nonnegative values. Since $\ell_0(\mu)$ is bounded below on the relevant support, $\xi(\mu)=c$ permits only finitely many possibilities for $\ell_0(\mu)$ and for the values of the simple roots added. Each such list is a slice. Start by fixing $\ell_0$, then process the roots in order of first appearance using (6). A new root can be used because its pairing with $\ell_0$ was already negative, or it is adjacent to a previously used root. In the latter case its pairing with the current sum of slice forms is strictly negative by the earlier perturbation. Products of slice indicators are slice indicators. This proves the asserted spherical locality.

## Inputs and scope

* HY v2, §§2.8–2.10, 4.2–4.3, 7, SHA-256 of the PDF fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17.
* Haines–Kottwitz–Prasad, arXiv:math/0309168v3, §§4.2–4.3 and 5.6, SHA-256 of the PDF f3469311d014d1b06420dd0ab5aae0b90570f5521cc9d57a1abbc21014568c1d.

The general non-spherical assertion would require control of all compact types and of the corresponding Levi factors. The scalar Satake inversion in (3) supplies no such result.
