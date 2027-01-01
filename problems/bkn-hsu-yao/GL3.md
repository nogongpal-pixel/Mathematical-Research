# The $\mathrm{GL}_3$ matrix cut for $\operatorname{Sym}^4\otimes\det^{-1}$

**Model ID:** GPT-6 (exact ID unavailable)

This is a mathematical argument with external inputs. It has not been formalized in Lean. It addresses the example at the end of [Reduction.md](Reduction.md). There is no assertion of priority.

## Result and dependencies

Let $F$ be a finite extension of $\mathbb Q_p$. Put $G=\mathrm{GL}_3(F)$, $z=\det g$, $A=zg$, $\rho=\operatorname{Sym}^4(\mathrm{std})\otimes\det^{-1}$ on the dual group, trivial on the Weil group. Write

$$
 X=\{(A,z):\det A=z^4\},\qquad
 \mathcal S=\mathcal S_\rho(G).
$$

Use [Hsu–Yao v2](https://arxiv.org/pdf/2607.28507v2) (HY), §§4.2–4.3, with the actual $\mathrm{GL}_n$ local factors. Assume the following external inputs.

* Use the compact support conclusion of HY Corollary 7.1.1, translation invariance of the Schwartz spaces, and (S2) for normalized constant terms of translates, as in HY Lemma 4.10. We only require these properties on this example and its Levis. Use HY Theorem 2.4 for injectivity on compactly supported functions. We use no universal duality axiom for representations with arbitrary Weil action.
* Use the local Radon inversion statement for arbitrary parabolics in Jonathan Wang, [*On an invariant bilinear form on the space of automorphic forms via asymptotics*, arXiv:1609.00400v2](https://arxiv.org/pdf/1609.00400v2#page=13), Proposition 2.8.5, including the essentially bounded kernel of §§2.4–2.7. This is an input at the strength stated by Wang. His Theorem 2.7.4 points out that the cited precursor is stated for a Borel.
* Use the filtration form of the geometric lemma for normalized Jacquet modules (Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups I*, §2.12, or Renard VI.5.1). HY Theorem 5.8 gives only the semisimplification. Also use the discrete series classification and segment Jacquet formula for $\mathrm{GL}_n$ through $n=3$, the usual Weil–Deligne parameters of these representations, and compatibility with parabolic induction in generic position. The exact cases used are listed in §5 below. Use the ordinary split torus correspondence.

**Claim under these inputs.** Every locally constant function on $X$ preserves $\mathcal S$ under multiplication. In particular the $A_{11}$ test holds at arbitrary compact level.

We use the two parabolics in descending order of the pivot rank. The rank-two step first controls the entire rank-two boundary. In the rank-one step this control removes the error in passing from an averaged section to an actual restriction.

## 1. Blocks and a spectral condition

Write $\mathcal O$ for the integer ring, $v$ for normalized valuation, $\varpi$ for a uniformizer, and use the maximum norm on matrices. Put $K=\mathrm{GL}_3(\mathcal O)$. For $r=2,1$ let $P=MN$ be the standard upper block parabolic of type $(r,3-r)$, $\bar N$ its opposite radical, and $\delta=\delta_P$. For $m=(a,b)\in M$ set

$$
 C=za,\quad D=zb,\quad \det C\det D=z^4,\quad
 \ell(m)=v(\det C),\qquad z=\det m .
$$

In a fixed $\ell$-shell where $C$ is bounded, $C^{-1}$ is bounded as well. In both cases

$$
 \delta(m)^{1/2}=|\det C|^{3/2}|z|^{-2r}.
 \tag{1}
$$

Call $\rho_0$ the direct summand of $\rho|_{\widehat M}$ having no symmetric-power entries from the first block. It is

$$
 \rho_0=\operatorname{Sym}^4(V_b)\otimes(\det V_a\det V_b)^{-1}.
$$

Under $\det C=(\det m)^r\det a$, the heights of the summands $\operatorname{Sym}^i(V_a)\otimes\operatorname{Sym}^{4-i}(V_b)\otimes\det^{-1}$ are exactly $i$. In particular $\rho_0$ has height zero.

For a uniformly smooth function $H$ supported in one $\ell$-shell with $C,D$ bounded, let **condition (F)** mean that every Levi test on $M$ as in HY (S2) has Laurent numerator after multiplication by the inverse local factor for $\rho_0$. We can test this by formal central series. For a discrete inducing datum $\tau$, unramified parameter $\lambda$ and fixed compact-picture vectors, write $c_\lambda$ for the matrix coefficient. Use

$$
 \sum_j T^j \int_{v(\det m)=j} H(m)c_\lambda(m)\,dm.
 \tag{2}
$$

The sum is bounded below. Each shell is compact on the support and gives a Laurent polynomial in $\lambda$, by the compact picture. The inverse local factor is evaluated at the additional twist $T^{v\circ\det}$, so it has constant term one in $T$. Condition (F) requires a Laurent polynomial in $(\lambda,T)$ after multiplication. When (S1) holds, this test is equivalent to the ordinary Laurent condition by uniqueness of coefficients on a convergence cone. In particular a polynomial identity for (2) gives (S2) by multiplying the absolutely convergent series by the finite denominator polynomial. We shall only use (F) algebraically until the final test on $G$.

Finite sums on a shell obey (F), as do right and left translates, changing the shell index by the translation height. Indeed translating a coefficient inserts a Laurent polynomial family of compact-picture vectors with a common compact level. The central twist contributes only a monomial. An additional compact open cut of the scalar $u=C$ for $r=1$ is permitted. On the shell it is a finite sum of unit-character twists through $u$. They leave the $\rho_0$ factor unchanged because the height is zero.

For every translate $f'$ of $f\in\mathcal S$, the normalized constant term

$$
 1_{\ell=L}\delta(m)^{1/2}\int_N f'(mn)\,dn
 \tag{3}
$$

satisfies (F). Indeed it has the indicated support bounds and is uniformly smooth. Apply HY Lemma 4.10 and extract height $L$ by [CharacterCuts.md](CharacterCuts.md). Explicitly the inverse factor for the full restriction is $D_0 D_+$ with $D_0$ from $\rho_0$. Every nonconstant monomial in $D_+$ has strictly positive height. Thus the height-$L$ coefficient of $D_0$ times the transform is the height-$L$ coefficient of the Laurent numerator times $D_+^{-1}$, a finite sum.

## 2. What Radon inversion gives on a shell

Write a section $\Phi$ on $\bar N\backslash G$ as $\Phi(mk)$ by Iwasawa decomposition. Use the transform on $N\backslash G$ given by

$$
 (\mathcal J\Phi)(mk)=\int_N\Phi(mnk)\,dn .
$$

It commutes with left translation by $M$. Inversion of the argument sends $\Phi$ to a function on $G/\bar N$. At $k^{-1}m^{-1}$ Wang's operator $R_P$ in (2.6) gives $\delta(m)(\mathcal J\Phi)(mk)$ by the change of unipotent variable. Thus $\mathcal J$ differs from his operator by inversion and an output multiplier alone.

Suppose $\Phi$ is invariant on the right by an open subgroup of $K$ and vanishes for $\ell(m)<L_0$, uniformly in $k$. The integral is well-defined. In fact writing $n=\bar n' a' k'$ with $a'\in M$, one has
$$
 |\det a'_1|=\max(1,\|x\|),\qquad
 n=\begin{pmatrix}1&x\\0&1\end{pmatrix}.
$$
This follows by taking the maximum absolute value of the $r$-rowed minors of the top $r$ rows. One of the block sizes is one. Also $|\det a'|=1$. Thus the integral at fixed $\ell(m)$ uses only bounded $x$, and $\mathcal J\Phi$ has the same lower bound on $\ell$.

**Finite determination.** For fixed $L,k$ there are finitely many $a_j\in M$, $k_j\in K$ and scalars $c_j$ independent of $m$ such that

$$
 \Phi(mk)=\sum_j c_j(\mathcal J\Phi)(m a_j k_j)
 \quad\text{if }\ell(m)=L.
 \tag{4}
$$

The data can be taken uniformly for all $\Phi$ with the indicated lower bound and right level. To see this, apply Wang to the section $x\mapsto 1_{|\det x|=1}\Phi(mx)$ after inversion. Its total determinant valuation is zero. In Wang's notation the degree in the first Levi block is bounded **above** by $L-L_0$ because inversion negates it. The image of the positive coroot cone on the degree-zero line is the ray of nonnegative first-block degrees. This is exactly the support condition $C_{P^-,+}$ of Wang §2.5.1, and the corresponding output lies in $C_{P,-}$. The determinant cutoff commutes with the integral.

At the fixed point $k^{-1}$ the inverse (2.10) uses only a compact region of $G/N$ uniformly for this class of inputs. In detail, smooth the kernel by the common open subgroup fixing the input, as in Wang Lemma 2.5.2. The smoothed kernel has bounded support in $X_P$. Write $g_1\in G/N$ for the integration variable and $g_2=k^{-1}\in G/\bar N$. Since the second representative is compact, its Cartan component is trivial and Wang (2.3) on the slice represented by $(m_1,1)$ gives
$$
 \operatorname{ord}_M(g_1,g_2)=-w_0^M\operatorname{ord}_M(g_1).
$$
Wang Proposition 2.3.5 and Corollary 2.3.14 put the left side in a fixed bounded set minus $\Lambda_U^{\mathrm{pos},\mathbb Q}$. Thus $\operatorname{ord}_M(g_1)$ lies in a fixed bounded set plus $w_0^M\Lambda_U^{\mathrm{pos},\mathbb Q}$. Equivalently, use the compact translate of the closed embedding in Wang §2.3.15 and Proposition 2.3.16(i). This use of the cross-block cone is stronger than the ambient cone bound displayed in Lemma 2.5.2. Each generator of this cone is a cross-block coroot with first-block degree one. The upper bound on that degree therefore bounds every cone coefficient. Only finitely many Cartan vectors remain. The corresponding set in $G/N$ has compact closure by Iwasawa and Levi Cartan decomposition. On this compact set the fixed open level gives finitely many orbits. The inverse integral is consequently a finite sum of evaluations, absorbing Wang's output multiplier at each fixed argument into the scalar. Commutation of $\mathcal J$ with $M$ gives (4).

In particular if $1_{\ell=L}\delta^{1/2}(\mathcal J\Phi)(\,\cdot\, k)$ satisfies (F) for every $L,k$, then so does $1_{\ell=L}\delta^{1/2}\Phi(\,\cdot\, k)$, by translation and the multiplicativity of $\delta$.

## 3. The two restriction steps

We prove, for $r=2$ and then $r=1$, that for every $f\in\mathcal S$, $L\in\mathbb Z$, $k\in K$,

$$
 H(m)=1_{\ell=L}\delta(m)^{1/2} f(mk)
 \quad\text{satisfies (F).}
 \tag{5}
$$

Define the section on $\bar N\backslash G$ by

$$
 \Phi(mk)=\int_{\bar N\cap K} f(m\bar u k)\,d\bar u,
$$

using probability measure. This is well-defined because changing the Iwasawa decomposition acts on the integration set by a compact Levi conjugation and a translation in $\bar N\cap K$. It is right invariant at a common open level and has a uniform lower bound on $\ell$ by boundedness of $A$ on the support. Its supporting $C,D$ are bounded because $m\bar u$ has diagonal blocks $a,b$.

On a fixed shell compare the two pairs

$$
 \Phi(mk),\ f(mk)
 \qquad\text{and}\qquad
 (\mathcal J\Phi)(mk),\ \int_N f(mnk)\,dn .
 \tag{6}
$$

In the second pair only a fixed compact set of $n$ is needed. For $\mathcal J$ this follows from the minor bound in §2. For the ordinary integral, $C$, $C^{-1}$ and $Cx$ are bounded on the support. In the Iwasawa decomposition $n=\bar n' a' k'$ on this compact set the three factors can be chosen from compact sets. For example take representatives for the finitely many right $K$ cosets and vary the last factor. It follows that $C,D$ are bounded for every contributing $m$ in (6).

Both differences in (6) vanish if $\|D\|$ is sufficiently small, uniformly on the shell. Indeed conjugation by $m$ sends a bounded lower-block entry $y$ to $DyC^{-1}$, which is then in the left level of $f$. For the second pair apply this to both $\bar n'$ and $a'\bar u(a')^{-1}$, since
$$
 m n=m\bar n'a' k',\qquad
 \Phi(m n k)=\int_{\bar N\cap K} f(m a'\bar u k' k)\,d\bar u .
$$

### 3.1. Rank two

Here $D$ is scalar. Away from $D=0$ on a bounded shell as above, $|z|$ is bounded below. The differences in (6) consequently have compact support on $M$ and after multiplication by $\delta^{1/2}$ satisfy (F). Equations (3), (4) and (6), in that order, prove (5).

In this case $M\simeq \mathrm{GL}_2\times F^\times$ via $(C,z)$ and $\rho_0$ is the standard character on the dual of the $z$ coordinate. Indeed its cocharacter in the original coordinates is $(-1,-1,3)$, keeping $C$ fixed and taking $z$ to the scalar parameter. The only possible denominator in (F) for the central series at trivial $z$-character is $1-T$, and at any nontrivial unit character of $z$ the denominator is one. Consequently $H(C,z)$ in (5) is independent of $z$ for $|z|$ small, uniformly for $C$ on the shell.

Here are details of this last inference. The relevant functions of $C$ have common compact support in $\mathrm{GL}_2$ and a common level, so form a finite-dimensional space. Compact-level induced matrix coefficients on $\mathrm{GL}_2$ separate this space by Plancherel injectivity. Choose finitely many separating tests and use the finitely many unit characters permitted by the level in $z$. The coefficient sequences of each tested series eventually vanish or are constant by the preceding denominator bound. Inverting the finite tests and unit Fourier transform proves the assertion.

It follows from (1) that

$$
 |z|^{-4} f(A,z)\ \text{extends locally constantly across every rank-two point of }X.
 \tag{7}
$$

Indeed choose determinant-one row and column operations putting an invertible two-rowed minor in the top left. Near the point use the continuous chart

$$
 A=\begin{pmatrix}1&0\\s&1\end{pmatrix}
 \begin{pmatrix}C&0\\0&D\end{pmatrix}
 \begin{pmatrix}1&t\\0&1\end{pmatrix},\qquad \det C\ne0 .
 \tag{8}
$$

Uniform smoothness allows $s,t$ to be replaced by fixed representatives on small compact open boxes. Apply (5) to the resulting translates and use (1). The extension is unique since $z\ne0$ is dense in the chart.

### 3.2. A Levi calculation for rank one

Now $C=u$ is scalar. In the chart $u\ne0$ use the ambient space
$$
 Y=\{(u,D,z): u\in F^\times,\ u\det D=z^4\}.
$$

We need the following fact. On an $\ell$-shell, if $\Psi$ is compactly supported locally constant on $Y$ with support away from $D=0$ (the zero matrix), then $|z|^2\Psi$ restricted to $M$ satisfies (F).

For the torus tests take normalized constant terms of compact translates in the $\mathrm{GL}_2$ block. These have the form
$$
 |u|^{1/2}\int_F
 \Psi'\left(u,\begin{pmatrix}w&x\\0&z^4/(uw)\end{pmatrix},z\right)\,dx,
$$
up to fixed nonzero scalars and coordinate translations. Indeed the half-modulus is $|w||u|^{1/2}|z|^{-2}$ and changing unipotent variable contributes $|w|^{-1}$. These are restrictions of compactly supported locally constant functions to the toric closure with coordinates $(u,w,z^4/(uw),z)$, $u$ invertible. This follows by extending $\Psi'$ by compact open boxes before integration. The cone for $\rho_0$ has generating cocharacters $(0,i,1)$ in $(u,w,z)$ for $0\le i\le4$. The specified toric closure is normal, with generators $u^{\pm1}, w,z^4/(uw),z$. HY Proposition 6.11, or the split torus calculation there, and the compact-picture formula of HY Lemma 4.9 give the required numerator bounds.

For the discrete tests the $\mathrm{GL}_2$ representation is either supercuspidal or a twist of Steinberg. The former contributes no tail, since $\|D\|^2/|\det D|$ tends uniformly to infinity on the support as $z\to0$, whereas the coefficient has compact support modulo center. For the latter write the inducing datum as $\chi_1(a)\otimes\mathrm{St}_2(b)\chi_2(\det b)$ with unramified twists included. Since $a=u/z$ and $\det b=z^2/u$, the characters give
$$
 (\chi_1/\chi_2)(u)\,(\chi_2^2/\chi_1)(z).
$$
On a pivot chart for $D$ with pivot $w$ bounded away from zero the two unipotent coordinates are bounded. The Haar density in these coordinates is proportional to $|w|^2|u||z|^{-4}$ times additive measures on the unipotents and multiplicative measures on $u,w,z$. This is the big-cell half-modulus squared. The torus change $(a,b_1,b_2)\mapsto(u,w,z)$ is unimodular with inverse $(u/z,w/z,z^3/(uw))$.

For $|z|$ sufficiently small, the untwisted Steinberg coefficient is a constant times $|z|^4/(|w|^2|u|)$ on each of finitely many unipotent boxes. Indeed in the projective-line model the diagonal coefficient is the integral of $\phi(uw^2z^{-4}x)-\phi(\infty)$ against a mass-zero measure of constant density near zero, as in [RankOne.md](RankOne.md), §4. The density cancels. The remaining test function on this compact chart is eventually independent of $z$ as $z\to0$. The tail therefore needs at most the Tate factor for $(\chi_2^2/\chi_1)|\cdot|^2$, precisely the $\rho_0$ factor on this Steinberg parameter, with the additional formal twist in (2). This proves the fact.

### 3.3. Rank one

Return to (6) with $r=1$. On the support of either difference we may impose $\|D\|\ge\epsilon>0$ by the small-$D$ argument. At $z=0$ every block-diagonal point here has rank two. The same holds after all multiplications by the compact families of matrices in (6), since these are invertible. Consequently each difference, divided by $|z|^4$, extends locally constantly on this region of $Y$ by (7). For the integrals this follows by compactness of the parameter sets and the continuous choices on finitely many pieces described above. Unit factors arising from determinants of $k$ have absolute value one. Impose compact open bounds on $C,D$ containing the supports and extend the differences by zero on the remaining region, in particular where $D$ is small.

By (1), each difference multiplied by $\delta^{1/2}$ is now $|z|^2\Psi$ of §3.2, so satisfies (F). Equations (3), (4) and (6) give (5) also at rank one. In this conclusion one may cut $u$ further by any compact open subset and restrict to $\|D\|\le\epsilon$ for any $\epsilon>0$. The $u$ cut was explained in §1. Removing $\|D\|>\epsilon$ subtracts another function of §3.2, by (7).


## 4. Uniform matrix-coefficient descent

Here is the asymptotic statement needed for (8), including the case when the smaller block itself approaches a singular matrix. For a fixed admissible smooth representation $\pi$ of $G$, fixed smooth vector and covector, write $c$ for their coefficient. For $\|D\|\|C^{-1}\|$ sufficiently small we have
$$
 c(m)=\delta(m)^{-1/2} c'(m),
 \tag{9}
$$
where $c'$ is a fixed smooth coefficient of the **normalized** Jacquet module $r_{\bar P}\pi$. The threshold can depend on $\pi$ and the vectors.

To verify uniformity, let $J=1+\varpi^a\operatorname{Mat}_3(\mathcal O)$, $a\ge1$, fix both vectors. Write $e_J$ for normalized averaging, $J_M=J\cap M$, $J_N=J\cap N$, $J_-=J\cap\bar N$. Gaussian elimination gives $e_J=e_{J_-} e_{J_M} e_{J_N}$ as well as the reverse factorization, for example by passing to finite quotients. Let $p$ be the unnormalized quotient by $\bar N$. Put $t_0=\operatorname{diag}(I_r,\varpi I_{3-r})$.

The kernel of $p$ in the finite-dimensional space $\pi^J$ is killed by $e_J\pi(t_0^b)$ for all sufficiently large $b$. Indeed a basis is made of finite sums of differences $\pi(\bar n)y-y$, and $t_0^b\bar n t_0^{-b}$ eventually belongs to $J_-$. Fix one such $b$. If $\|D\|\|C^{-1}\|\le|\varpi|^b$, write $m=t_0^b m'$. For the fixed vector $v_0$, $\pi(m')v_0$ is $J_N$-fixed because $(m')^{-1}J_Nm'\subset J_N$. Also $e_J\pi(t_0^b)$ is unchanged by inserting $e_{J_-}e_{J_M}$ on its right. Consequently
$$
 e_J\pi(m)v_0=e_J\pi(t_0^b)e_J\pi(m')v_0,\qquad
 p(e_J\pi(m')v_0)=e_{J_M}\pi_{\bar N}(m')p(v_0)
$$
where $\pi_{\bar N}$ is the unnormalized action. The original covector composed with $e_J\pi(t_0^b)$ on $\pi^J$ thus factors through $p(\pi^J)$. Extend the resulting functional to the quotient and average by $J_M$. Absorbing the fixed $t_0^{-b}$ into that functional gives a coefficient of the unnormalized action at $m$. Passing to the normalized Jacquet action gives exactly (9), because $\delta_{\bar P}=\delta^{-1}$.

## 5. The allowed denominators

Fix a test $\pi_\lambda=\operatorname{Ind}_Q^G(\sigma\lambda)$ in HY (S2). For generic unitary $\lambda$ the normalized Jacquet coefficients in (9) are sums of coefficients of induced Levi tests for (F), possibly at nonunitary unramified shifts. Moreover for each such term the inverse factor of $\rho_0$ divides
$$
 D_\lambda(T)=L(0,\sigma\lambda\,T^{v\circ\det},\rho|_{\widehat L_Q})^{-1},
$$
where $L_Q$ is the inducing Levi. This divisibility is in $\mathbb C[T]$.


For clarity, the geometric lemma in filtration form (Bernstein–Zelevinsky §2.12) indexes the pieces by distributions of the inducing discrete blocks among the two rows of $M$. A supercuspidal block has to stay intact. Here the only other discrete blocks are twists of $\mathrm{St}_2$ and $\mathrm{St}_3$. In the normalized lower Jacquet module a Steinberg segment of length $n$ contributes the consecutive pieces of its list
$$
 (n-1)/2,\ (n-3)/2,\ \ldots,\ -(n-1)/2
$$
given to the last row first, carrying the same twisting character. Each row then uses normalized induction of its pieces. This is precisely the segment Jacquet input. Distinct distributions have generically distinct central characters on $M$, since evaluation on $\varpi I$ in a row has variable part the product of the independent twist parameters raised to the sizes assigned to that row. The resulting central operators split the filtration. Indeed choose one linear combination separating the finitely many scalars, then its minimal polynomial divides the product of the distinct linear factors. Thus coefficients of the layers suffice.

In Weil–Deligne coordinates the full parameter and a layer's inducing parameter have the same Weil action after arranging the blocks. The latter deletes precisely the nilpotent arrows crossing the segment cuts. On the standard representation the arrows go toward increasing exponents, so the deleted arrows go from the first row into the second. Under the character $\det C$ their degrees are strictly negative. Hence their differentiated action on $\rho_0$ is zero because $\rho$ has no negative grades. The kernel of the retained nilpotent on $\rho_0$ is therefore a Weil-stable subspace of the kernel of the full nilpotent on $\rho$. Taking inertia invariants and the characteristic determinants of $1-T\operatorname{Frob}$ gives the divisibility, including multiplicities. The formal version of (F) permits specialization at each of the stated shifts.

## 6. Assembling the cut

Let $h$ be locally constant on $X$. Subtract $h(0,0)$, and restrict to the compact support closure of $f$. By a compact open cutoff one may take the resulting multiplier compactly supported away from the origin. The resulting product satisfies (S1), the twisted Harish-Chandra bounds and uniform smoothness by domination and compactness, as in [Reduction.md](Reduction.md).

Fix a generic unitary $\lambda$ as above and fixed test vectors. First use charts (8) with $r=1$ around the compact rank-one part of this support at $z=0$. Finitely many pivot positions and compact open boxes in $u,s,t$ suffice. Near each such point the multiplier is constant on a product of such a box with small bounds on $D,z$. One may use disjoint boxes: first partition the compact rank-one locus into disjoint compact open pieces lying in pivot charts. Choose disjoint open neighborhoods in $X$ of these pieces. Within each chart the rank-one locus has coordinates $(u,s,t)$ with $D=z=0$, so a finite disjoint rectangular refinement there extends to disjoint tubes by shrinking the bounds on $D,z$. Shrinking again if necessary makes (9) valid on these tubes. This uses only finitely many translates of $f$ and of the vectors, because the unipotent coordinates in (8) range over compact sets. For central series the explicit bound on $z$ may be dropped at the cost of finitely many shells.


What remains at $z=0$ is compact and entirely rank two. Use the same construction with $r=2$ and boxes in $C,s,t$ for $C$ invertible. The scalar $D$ is now determined by $C,z$ and tends uniformly to zero. For this case one may cut $C$ to any of the indicated boxes in (5). Indeed by (7) and (1) the function $H(C,z)$ is eventually locally constant independently of $z$, with $C$ in a fixed compact set of $\mathrm{GL}_2$. This property survives the box cut and implies (F) directly by the one Tate factor from §3.1. After both ranks have been handled the remaining support is compact in $G$.

On each tube, (8) has Haar density proportional to $\delta(m)\,ds\,dt\,dm$ by invariance under left $\bar N$, right $N$ and left $M$. After a finite partition, the unipotents in the two coefficients can be replaced by fixed representatives by smoothness. The Haar factor times the translated $f$ times (9) now gives exactly
$$
  \big(\delta(m)^{1/2} f'(m)\big)c'(m).
$$
All row and column permutations used here can be made with determinant one. The cut on the parenthesized expression is permitted by (5) and §§3.3, 6, subdividing into the finitely many relevant heights. Thus (F) and §5 show that multiplication of the central series by $D_\lambda(T)$ yields a Laurent polynomial in $T$ for each generic unitary $\lambda$.

Finally the coefficients of this product are Laurent polynomials in $\lambda$ by compactness of every $z$-shell on the original support and the compact-picture formula. There are only countably many coefficients. If infinitely many were nonzero as Laurent polynomials, their nonvanishing sets on the unitary torus would be open dense. By Baire they would all be nonzero at a common generic unitary parameter, a contradiction. Thus the polynomial bound in $T$ holds identically with Laurent coefficients in $\lambda$. Evaluating the formal identity on the absolute convergence region gives (S2), including at nongeneric twists by meromorphic continuation. This proves the claim subject to the inputs listed above.

## Source record

* HY v2, PDF SHA-256 fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17.
* Wang v2, PDF SHA-256 cf6a176467518e36bbfed33805130a51ab8e82d658d4de76bff3dcd419e9cfca. The argument uses the arbitrary-parabolic assertion on pp. 10–13, with §§2.3–2.5 for the support convention.
* The geometric lemma, discrete series and parameter facts in §5 are external inputs. The formal power-series comparison works one unitary parameter at a time and does not require a uniform choice of Jacquet projectors or thresholds.

