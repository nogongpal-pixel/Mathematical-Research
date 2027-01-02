# The discrete pairing in relative corank two

<!-- Model ID: GPT-6 (exact ID unavailable) -->

This note gives a conditional proof of the discrete pairing for **all supercuspidal supports of corank two in a split group**, including nontoral supports. The proof uses chambers of parabolics with a fixed Levi. It applies independently of Hecke parameters and of a geometric realization of the Bernstein block. The central hypothesis on parameters is stronger than equality of scalar gamma factors.

## 1. Statement and inputs

Use a split connected reductive group $G$ over a nonarchimedean local field, the degree-one representation $\rho$ of the article with commuting bounded Weil action, $d=v_F\circ\nu$, and
$$
 D(\tau,W;t)=L(0,\tau\nu_t,W)^{-1},\qquad \nu_t(g)=t^{d(g)} .
$$
Let $\pi$ be an irreducible unitary discrete series modulo center, with supercuspidal support $(S,\kappa)$ satisfying
$$
 \dim A_S-\dim A_G=2
$$
for the connected split centers. Use normalized induction and Jacquet restriction. The inputs are as follows.

* Use the article's (S) in its shell form for the face representations and their Levi restrictions, including Weyl transport. In particular tests on an induction of a twisted unitary discrete datum give Laurent polynomial identities in $t$ after multiplication by $D$ of that datum. These coefficient identities hold over the whole unramified twist torus, so one may evaluate them on a first-order unramified twist. The shell support and degree bounds are those of (S).
* Use the geometric lemma in filtration form, exactness and transitivity, supercuspidal support, the subrepresentation theorem, normalized adjunction, Casselman's pairing $(r_Q V)^\vee\simeq r_{\bar Q}(V^\vee)$, the finite-length form of Casselman's square-integrability criterion and the Bernstein center theorem. See Hsu–Yao §5.2, Bernstein–Zelevinsky I §2.12, Bernstein–Deligne on the Bernstein center, and Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, §4.2.
* Use tempered parameters for unitary discrete series, unramified twisting and conjugation, and **compatibility of the infinitesimal Weil parameter with supercuspidal support** for the discrete series involved. Specifically if a discrete series up to twist has support $(S,\kappa)$, the Weil representation of its Weil–Deligne parameter, including the diagonal shift from $\mathrm{SL}_2$, is conjugate in its own dual group to the one induced from this support. This is required for $\pi$ and for the essentially discrete series of intermediate Levis below. Use their actual Weil–Deligne factors. No compatibility of the nilpotent operators is assumed.

**Theorem.** Let $b$ be an integral anti-dominant character nonnegative on the weights, $M$ the full zero Levi, $P=MU$ standard, and $R=(\rho_M)_{b=0}$. For $p\in\mathcal S_R(M)$ and any smooth coefficient $c$ of $r_P^G\pi$ one has
$$
 D(\pi,\rho;t)\sum_j t^j\int_{d(m)=j}p(m)c(m)\,dm
             \ \in\ \mathbb C[t,t^{-1}]. \tag{1}
$$
Take compact tests for $R=0$. The assertion is conditional on the stated inputs. Together with the fixed-test theorem and the maximal-support comparison it supplies the discrete check in split semisimple rank three when combined with the separate principal-block theorem for toral support. The latter theorem has its own additional hypotheses.

For $M=G$ use the direct summand property. Otherwise split $r_P\pi$ by actual $M$-supercuspidal support using Bernstein projectors on a finite length module. By the geometric lemma each support is represented by a conjugate of $(S,\kappa)$ with $S\subseteq M$. Fix one and use that representative for the rest of the proof. Either $M=S$ or $M$ is maximal proper in $G$ and $S$ maximal proper in $M$.

## 2. The plane of parabolics

Choose a Weyl-invariant Euclidean metric and use it to identify character and cocharacter spaces over the reals. Put
$$
 E=X^*(S)_{\mathbb R}\ominus X^*(G)_{\mathbb R},\qquad
 \kappa=\eta|\cdot|^\lambda,\quad \lambda\in E,
$$
with $\eta$ unitary supercuspidal. Unitarity on $A_G$ gives the indicated location of $\lambda$. The absolute-value convention is $|\cdot|^\lambda(\mu(\varpi))=q^{-\langle\lambda,\mu\rangle}$. Parabolics with Levi $S$ are the chambers $C$ in $E$ cut out by the nonzero restrictions of the roots. Indeed relative signs can equally be read by evaluating dual roots on this plane, by the invariant metric. Let $Q_C$ be positive on $C$ and let
$$
 V_C=(r_{Q_C}^G\pi)_{(S,\kappa)}
$$
denote the actual generalized Bernstein summand in the category of $S$. Call $C$ occupied if $V_C\ne0$. The embedding in supercuspidal induction and the geometric lemma give
$$
 \operatorname{length} V_C\le
 |\operatorname{Stab}_{N_W(S)/W_S}(\kappa)|.                  \tag{2}
$$
Every surviving double coset for an $S$-Jacquet module carries one conjugate supercuspidal, and the indices giving the same datum differ by this stabilizer. There is some occupied chamber by adjunction and conjugacy. By Casselman's strict criterion
$$
                 (\lambda,x)>0\qquad(0\ne x\in\overline C)
                 \quad\text{for every occupied }C.           \tag{3}
$$
Thus $\lambda\ne0$. The normalizer quotient acts faithfully and orthogonally on $E$, since the pointwise stabilizer is $W_S$. A stabilizer of the nonzero vector $\lambda$ has order at most two. If the bound in (2) is two write $s$ for its reflection, with axis $\mathbb R\lambda$.

For a wall ray $H$ write $T_H$ for the intermediate Levi, $P_H$ the parabolic positive there, and
$$
 J_H=(r_{P_H}^G\pi)_{(S,\kappa)\bmod T_H}.
$$
The two adjacent chambers $C,C'$ give opposite parabolics $Q=Q_C\cap T_H$, $\bar Q=Q_{C'}\cap T_H$ of $T_H$. The indicated summands of $r_Q J_H,r_{\bar Q}J_H$ are $V_C,V_{C'}$ by transitivity. These two functors together detect every nonzero subquotient in this support class. Indeed each simple embeds in supercuspidal induction. Conjugate its inducing pair in $T_H$ to exactly $(S,\kappa)$, leaving only the two parabolics. Exactness proves the assertion. In particular the two adjunction maps give an injection
$$
 J_H\hookrightarrow i_Q^{T_H}V_C\ \oplus\ i_{\bar Q}^{T_H}V_{C'} .       \tag{4}
$$
On any subobject the adjoints are the corresponding projected Jacquet maps by naturality. A simple subobject in the kernel would have both maps zero, contrary to exactness and detection. Applying the two exact functors to a composition series shows also that the sum of the two projected lengths bounds the original length from above.

Write $\lambda=\lambda_H+\lambda^\perp_H$ for its projections to the line of $H$ and the normal line. Suppose $C$ is occupied, $C'$ vacant and $\lambda$ is strictly on the $C$ side of the wall. Each simple constituent of $J_H$ is then discrete after removal of the central twist $|\cdot|^{\lambda_H}$. Indeed proper nonzero Jacquet modules can occur only for a parabolic whose Levi is conjugate to $S$, since $S$ is maximal in $T_H$. Their exponents transport to the indicated pair by a conjugation of the pair and parabolic together. Only the $C$ orientation can occur, exactly the strict rank-one inequality. The central character after removal is unitary. We call this the one-sided case.

## 3. Moving a nilpotent between chambers

Write $r$ for the infinitesimal Weil parameter of $\kappa$ and $e$ for its raising nilpotent. In dual Lie algebras use subscripts $j$ for inertia-fixed spaces with geometric Frobenius eigenvalue $q^{-j}$ under $r$. The infinitesimal parameter hypothesis represents the nilpotent of $\pi$ by some $N\in\mathfrak g_1$ with this same $r$. We allow conjugation by $Z_{\widehat G}(r)^\circ$. Denote dual radicals by $\mathfrak u_C,\mathfrak u_H$.

The two facts below use the adjoint representation. Each relevant radical and each relative weight space in it is stable under the smaller Levi. Hence it is stable under the bounded Weil part and the $\mathrm{SL}_2$ of the tempered datum before twisting.

1. For a tempered parameter and its raising operator $n$ one has $[n,\mathfrak g_0]=\mathfrak g_1$. In the adjoint $\mathrm{SL}_2$ strings each step with eigenvalue $q^{-1}$ has a predecessor of eigenvalue $1$. In particular its centralizer orbit under $Z_{\widehat G}(r)^\circ$ is open in $\mathfrak g_1$. If a Levi parameter tempered up to a weakly dominant central shift has the same infinitesimal Weil parameter, with nilpotent $n_0$, then $n$ is conjugate to $n_0$ plus a positive radical element. Indeed the bracket from degree zero to one for $n_0$ is onto in the Levi, and on the opposite radical by the same strings, whose real shifts there are nonpositive. For real shift $u\le0$ a degree-one vector lies at internal exponent $1-u\ge1$, so its string has a predecessor with the required phase and inertia type. The differential of $(g,x)\mapsto\operatorname{Ad}(g)(n_0+x)$ on the centralizer times the degree-one positive radical is onto at $(1,0)$. Its image meets the open orbit. This argument applies unchanged after removing a common central twist.
2. Suppose $N=e+x$ with $x\in(\mathfrak u_C)_1$. To cross to $C'$ over $H$, suppose $\lambda$ lies on the $C'$ side or on the wall. Then $N$ can be conjugated to $e+y$ with $y\in(\mathfrak u_H)_1$, hence in $(\mathfrak u_{C'})_1$ too. In fact, in the rank-one Levi $T_H$ the positive radical for $Q$ has nonpositive shifts relative to $\eta$. Filter it by positive multiples of the relative root. On each such piece $\mathfrak v$, $[e,\mathfrak v_0]=\mathfrak v_1$ by the string argument. Remove the projected components successively in increasing order by exponentiating degree-zero root-space sums in the radical. Higher brackets have strictly larger relative degree. These conjugations centralize $r$ and preserve $\mathfrak u_H$. In particular this removal does not introduce roots outside the chamber's original radical.

**Claim.** For every occupied $C$ one can take
$$
                        N=e+x,\qquad x\in(\mathfrak u_C)_1.           \tag{5}
$$
To prove this, locate rays by signed angle from $\lambda$. By (3) an occupied closed chamber lies strictly between $-90^\circ$ and $90^\circ$. From $C$ move away from $\lambda$ across consecutive occupied chambers until the next chamber is vacant. If $\lambda$ lies inside $C$, either direction can be used. If it lies on one endpoint, move away from that endpoint. At the last boundary $H$ the occupied side contains $\lambda$ strictly. Choose a simple constituent of $J_H$. It is essentially discrete by the one-sided case. Its central shift $\lambda_H$ points along $H$ by (3), hence is dominant for $P_H$. Inside $T_H$ the remaining shift $\lambda^\perp_H$ is positive toward the occupied chamber. Apply fact 1 first to the intermediate and ambient parameters, then inside $T_H$ to the supercuspidal and intermediate parameters. The second conjugation preserves the larger positive radical. This gives (5) for the outermost occupied chamber. When returning toward the original $C$, every wall crossed has $\lambda$ on the destination side. Fact 2 proves (5) along the entire return path.

In particular, if $H$ has an occupied neighbor on the side away from $\lambda$, or if $\lambda$ is on $H$ and a neighbor is occupied, we obtain
$$
                        N=e+y,\qquad y\in(\mathfrak u_H)_1.           \tag{6}
$$
Any $\mathfrak u_C$ in (5) kills the zero-degree space for an exposing character with $-b$ projecting inside $C$. Any $\mathfrak u_H$ in (6) kills the zero-degree space with $-b$ projecting to $H$. This follows from strictly negative $b$-degree on that radical. Thus (5) and (6) give the corresponding divisibilities $D(\kappa,R|_{\widehat S};t)\mid D(\pi,\rho;t)$ by embedding the inertia-fixed Frobenius kernels.

## 4. Where a nonsplit $V_C$ can occur

First, if $V_C$ is nonsplit then it has length two and is the first-order twist
$$
 V_C\simeq\kappa_\epsilon,\qquad
 \kappa_\epsilon(x)=\kappa(x)(1+\epsilon\,\ell(x)),\quad
 \epsilon^2=0,                                                      \tag{7}
$$
over $\mathbb C[\epsilon]/(\epsilon^2)$, regarded as a complex representation. Here $\ell$ is a nonzero additive unramified character. For details, the action on any central element divided by the character of $\kappa$ differs from the identity by a map from the simple quotient to the simple submodule. Fix an identification of both simples. These maps are scalars times the same square-zero endomorphism by Schur's lemma. The scalars are additive, vanish on compact subgroups and extend uniquely from $A_S$ to an unramified additive character of $S$ by the valuation lattice up to finite index. The rest of the center has finite quotient modulo $A_S$ and compact elements. Untwist using this square-zero endomorphism and the extension. The resulting representation, after a scalar real twist, has unitary central character and only unitary supercuspidal constituents. It is semisimple by the square-integrability criterion. Indeed a finite-length admissible module with fixed unitary central character satisfying the strict inequalities has an invariant positive inner product, obtained by integrating coefficient pairings modulo center against finitely many generators of the smooth dual. Every invariant submodule has an invariant orthogonal complement by taking projections in finite-dimensional compact invariants. Restoring the nilpotent twist gives (7).

Under the Euclidean identification, the infinitesimal direction $\ell$ in (7) is in the complexification of the line perpendicular to $\lambda$ in $E$.

Let $A$ be the coordinate ring of the unramified twist torus of $S$. The compact picture of $i_{Q_C}^G(\kappa x)$ over $A$ is a smooth complex representation free over $A$. At any fixed compact open level in the maximal compact subgroup it is the scalar extension of the finite-dimensional space of compact-picture vectors. Each ambient Bernstein center element $z$ acts $A$-linearly by naturality. Its action is multiplication by the regular function $f_z(x)$ obtained from the supercuspidal support variety. To see this, restrict to the Zariski dense set of twists for which $\kappa x$ is unitary and has trivial stabilizer in the normalizer quotient. Indeed the unitary locus is a translate of a compact real torus of full dimension, and nonidentity normalizer elements act nontrivially on the twist lattice. On that set the induction is irreducible. It is unitary and semisimple, and adjunction and the geometric lemma bound the dimension of its endomorphism algebra by one, as the inducing datum occurs once in the Jacquet filtration. The asserted scalar action follows on these fibers from the Bernstein center theorem and then on the free family by regularity of the compact-level matrices. Specialization commutes with the action by naturality of the quotient maps.

On $i_{Q_C}^G\kappa_\epsilon$ the action is $f_z(1)+\epsilon\,df_z(\ell)$. The map from $\pi$ to that induction adjoint to $r_{Q_C}\pi\to V_C$ has nonzero reduction modulo $\epsilon$, since the further projection to $\kappa$ is surjective. On its image $z$ acts by $f_z(1)$. Multiplication by $\epsilon$ is nonzero on a vector with nonzero reduction in this free dual-number compact picture. Consequently $df_z(\ell)=0$ for all $z$.

The component of the Bernstein variety above this support is the unramified twist torus modulo the finite self-twists, followed by the finite group of inertial normalizers. The first quotient is étale. On the second torus the stabilizer at $\kappa$ is $\{1,s\}$, acting on tangent vectors by the indicated Weyl maps. The differentials at that point of invariant regular functions span the invariant covectors. Indeed prescribe first-order Taylor terms at the point, zero first jets at the other points in its orbit by the Chinese remainder theorem, and average over the finite group, scaling by the size of the orbit. Thus $\ell$ annihilates the invariant cotangent space, which proves the claim including vanishing in the $G$-central directions.

**One-sided boundary.** In the one-sided case of §2, $V_C$ is semisimple. Otherwise apply the same central untwisting to $J_H$. All its constituents have the same central character, obtained by restricting that of $\kappa$. Divide out that scalar on the center and take logarithms of the resulting unipotent actions. These are commuting nilpotent endomorphisms, additive on the center and zero on compact subgroups by smoothness. Extend them through the valuation lattice of $T_H$ and exponentiate their negatives to untwist. The logarithms preserve an original composition series and vanish on its successive quotients. These properties persist after extension, so the constituents do not change. The untwisting is trivial on unipotents, so the Jacquet vector spaces remain unchanged.

After removing the scalar real twist the resulting module has unitary central character and discrete constituents. It is semisimple by the argument for (7). Each simple has semisimple $S$-Jacquet module by the rank-one length argument in the maximal-support proposition. For any $a\in A_S(F)$ annihilated by the valuations of all rational characters of $T_H$, the restored action on the Jacquet module agrees with the untwisted action up to a scalar. It is diagonalizable, also on $V_C$. By (7), $\ell(a)=0$. These valuations span over the rationals the kernel of restriction to the characters of $T_H$. Hence $\ell\in X^*(T_H)_{\mathbb C}$. Its intersection with the previously obtained complex line perpendicular to $\lambda$ in $E$ is zero since $(\lambda,x)>0$ on the ray $H$ by (3). This contradicts nonsplitting.

**Walls without a normalizer reflection.** A wall with no reflection in $N_W(S)/W_S$ has $N_{W_{T_H}}(S)/W_S=1$. Across this wall $V_C$ and $V_{C'}$ are isomorphic as $S$-modules. To see this, the rank-one inductions of $\kappa$ from either side are irreducible. Their two normalized $S$-Jacquet modules are both a single $\kappa$ by the geometric lemma. In case of reducibility there would be exactly two constituents, one detected on each side. If the normal exponent is nonzero, the constituent occurring on the positive side is essentially discrete by the same argument as in §2. This is impossible because after the central twist it is unitary, and its nonzero Jacquet module forces the opposite Jacquet module nonzero by Casselman's duality and the conjugate-dual identification. For zero normal exponent the induction is unitary up to central twist, hence semisimple, and every summand must be detected on the inducing side by adjunction. This also excludes length two. Every simple in the support class therefore has both orientations present. The map from $J_H$ into the first summand of (4) alone is then injective by the detection argument. On the opposite Jacquet module it gives an injection $V_{C'}\hookrightarrow V_C$, since this induction has just one layer on that side. Interchanging the two sides and using finite length proves the assertion.

**The plane arrangement.** In the nonsplit case the normalizer quotient contains a reflection and is a finite dihedral group of order $2m$, with $m=1,2,3,4$ or $6$. Indeed the plane is equivariantly isomorphic to the quotient of the real character space of $S$ by that of $G$. It carries the lattice from the quotient of character lattices modulo torsion. Thus the trace of a generating rotation is integral. Its reflection lines are genuine arrangement walls. Otherwise the stabilizer in $W$ of a generic point on the line is just $W_S$. These lines subdivide the circle into sectors of width $180^\circ/m$, one of whose boundary lines is $\mathbb R\lambda$. In each open sector the modules $V_C$ are constant up to isomorphism by the preceding paragraph. Consequently an occupied entire sector must have closure strictly within the positive half-plane of (3).

For $m=1,2$ there is no such sector. For $m=3,4$ only the two sectors immediately adjacent to $\lambda$ are possible. Their outer boundary is one-sided with $\lambda$ toward the occupied side. This excludes a nonsplit module. For $m=6$ there can also be the sectors at angles between $30^\circ$ and $60^\circ$ on either side, but those have the same one-sided outer boundary when occupied. Thus the only possible nonsplit sectors abut $\lambda$, with outer boundary at $30^\circ$.

In this last case there are **no additional arrangement lines**. The group of order twelve acts on unoriented lines modulo its half turn. Any line outside the six reflection lines has orbit of size six. The only other lines fixed by reflections would be perpendicular to their axes, already among the six. Twelve lines in total are impossible for a corank-two Levi. Here are details of the finite root-system bound. In a reducible root system the two omissions are either in one component or give just two independent lines. Type $A$ restricts to differences of three block coordinates, hence at most three lines. For types $B,C,D$, the central plane is defined in the usual orthogonal coordinates by signed equalities and possibly zero coordinates. There are two independent coordinates, so the restrictions lie on the four directions $x,y,x+y,x-y$. For the exceptional diagrams the following exact enumeration of root coefficients suffices. The two omitted simple coordinates of a positive root give its restricted direction in the relative simple basis. The counts of pairs of omissions by number of distinct lines are

| type | 3 | 4 | 5 | 6 | 8 |
|---|---:|---:|---:|---:|---:|
| $E_6$ | 1 | 8 | 5 | 1 | 0 |
| $E_7$ | 0 | 5 | 5 | 11 | 0 |
| $E_8$ | 0 | 1 | 0 | 11 | 16 |
| $F_4$ | 0 | 1 | 0 | 5 | 0 |
| $G_2$ | 0 | 0 | 0 | 1 | 0 |

The enumeration is below. The accompanying script `verify_planes.py` checks the table and the numbers of roots. The queue starts with the simple roots and closes under simple reflections. Each operation preserves the finite root set, and every root is Weyl-conjugate to a simple one. Taking the primitive pair counts each positive direction once.

~~~python
from itertools import combinations
from collections import Counter
from math import gcd

for f,n in [('E',6),('E',7),('E',8),('F',4),('G',2)]:
    C=[[2*int(i==j)-int(abs(i-j)==1) for j in range(n)] for i in range(n)]
    if f=='E':
        C[-1][-2]=C[-2][-1]=0
        C[-1][2]=C[2][-1]=-1
    if f=='F': C[1][2]=-2
    if f=='G': C[0][1]=-3
    roots={tuple(int(i==j) for i in range(n)) for j in range(n)}
    todo=list(roots)
    while todo:
        r=todo.pop()
        for i in range(n):
            v=list(r)
            v[i]-=sum(a*b for a,b in zip(r,C[i]))
            v=tuple(v)
            if v not in roots:
                roots.add(v)
                todo.append(v)
    counts=Counter()
    for i,j in combinations(range(n),2):
        directions={tuple(y//gcd(r[i],r[j]) for y in (r[i],r[j]))
                    for r in roots if r[i]>0 or r[j]>0}
        counts[len(directions)]+=1
    print(f,n,len(roots),counts)
~~~

We have proved the following precise restriction. If $V_C$ is nonsplit, $C$ is a single chamber of angle $30^\circ$ adjacent to the positive ray of $\lambda$. Its neighbor across the other wall is occupied and has semisimple module. Indeed vacancy would contradict the one-sided result. Between that other wall ray $H$ and $sH$ the only interior wall ray is $\mathbb R_{>0}\lambda$.

## 5. Minimal support Levi and the semisimple wall cases

Write $D=D(\pi,\rho;t)$. If $M=S$ and $V_C$ is semisimple, use (5) and the shell form of (S2) for $\kappa$. If $M=S$ and $V_C$ is nonsplit, write $sR$ for the weight subspace transported by a normalizer representative, independent of the choice since $R$ is $\widehat S$-stable. Apply (5) and remove the wall of $\lambda$ by fact 2. Since $C,sC$ are adjacent there, the result is
$$
             N=e+x,\qquad x\in\mathfrak u_C\cap\mathfrak u_{sC}.
$$
The action of $x$ kills both $R$ and $sR$. The full inertia-fixed $e$-kernel on $R+sR$ therefore embeds in the ambient kernel.

Here is why this gives the needed order even on (7). Write $Z_0=D(\kappa,R;t)$ and evaluate the unramified polynomial at (7), giving $Z_0+\epsilon Z'_0$. The shell test says this polynomial times the operator series is Laurent over the dual numbers. Its scalar part is cleared by $Z_0$ and the first derivative is cleared by $Z_0$ times a single extra factor at each pole of $Z'_0/Z_0$, by differentiating the quotient. Those poles are at most simple, by the product formula for the determinant under central twisting. If the multiplicities at $a$ of the inertia-fixed $e$-kernel on $R$ and $R+sR$ are equal, the $a$-kernel on $R$ is contained in $sR$. Indeed the $a$-kernel on $sR$ has the same dimension by conjugation compatibility since $s$ stabilizes $\kappa$. Every weight in $R\cap sR$ annihilates $b-sb$, a nonzero multiple of the twist direction $\ell$ since $-b$ projects to an interior chamber point. Thus no factor at $a$ varies to first order. This proves regularity of $Z'_0/Z_0$ at $t=a^{-1}$ whenever there is no multiplicity gap. It proves (1) on $V_C$.

Let $M=T_H$ and choose the ray $H$ in the direction of the projection of $-b$. If the one-sided case of §2 holds, the central untwisting in §4 actually leaves no nilpotent central action on $J_H$. Indeed the central action on the only nonzero $V_C$ is semisimple as just proved. For each central element minus its scalar, its image in $J_H$ has both indicated Jacquet modules zero by exactness. Detection forces the image zero. The unitary twist of $J_H$ is therefore semisimple discrete. For each summand fact 1, with central shift pointing along $H$, gives the inverse-factor divisibility on $R$. This proves (1).

Otherwise, if $J_H\ne0$, (6) applies. If both neighboring modules are semisimple, (4) and the shell test on the two normalized inductions reduce to the supercuspidal polynomial
$$
                       Z_0(t)=D(\kappa,R|_{\widehat S};t),
$$
which divides $D$ by (6). If $H$ is the positive ray of $\lambda$ and one module is nonsplit, the reflection $s$ is represented in $W_{T_H}$ normalizing $S$ since it fixes the ray pointwise. In particular $sR=R$. Conjugation by $s$ fixes $\kappa$ and negates the first-order direction in (7). Thus $D(\kappa_\epsilon,R|_{\widehat S};t)$ is unchanged under $\epsilon\mapsto-\epsilon$ by equivariance, so its first-order term vanishes. The shell test on either induced module in (4) therefore has the scalar denominator $Z_0$ even for a nonsplit inducing module. This again proves (1). Throughout, a nonstandard inducing parabolic may first be conjugated in $M$, using (S) and conjugation of its data.

## 6. The last wall and the first derivative

It remains to treat $H$ at angle $30^\circ$ to $\lambda$ where one neighboring module $V_C$ is nonsplit. Write $C$ for the inner chamber and $C'$ for the outer one. We know $V_C=\kappa_\epsilon$ as in (7) and $V_{C'}$ is semisimple and nonzero. By (4) it suffices to treat the image $Y$ of $J_H$ in $i_Q^M\kappa_\epsilon$, since the opposite term is cleared by $Z_0$ as above. Let $\bar Y$ denote the image in $i_Q^M\kappa$ on reduction modulo $\epsilon$.

**The reduction.** In the opposite Jacquet module of $i_Q^M\kappa_\epsilon$ the summand of support $\kappa$ is exactly $\kappa_\epsilon$, naturally in reduction. Indeed the other possible normalizer element in $M$ reflects across $H$, so it changes the real exponent $\lambda$. This follows from the rank-one geometric lemma, with the open-cell layer for the opposite parabolic, or from the exact functorial filtration. The image of the semisimple $V_{C'}$ in this nonsplit length-two module is contained in its unique simple submodule $\epsilon\kappa_\epsilon$. Thus the projected opposite Jacquet module of $\bar Y$ is zero. On the $Q$ side its projected Jacquet module has length at most one by the same geometric lemma with inducing data $\kappa$. Detection implies that $\bar Y$ is zero or a single irreducible representation $\tau$. In the nonzero case $\tau$ is discrete up to the central shift $\lambda_H$, since only the orientation with positive normal exponent is present. Write
$$
                        Z_1(t)=D(\tau,R;t)
$$
in that case. As before, $Z_1\mid D$ by fact 1.

**The analytic estimate.** Use the induced family on a fixed compact picture. Twisting $\kappa$ in the direction $\ell$ and restricting to first order gives the representation used above, with inverse polynomial
$$
             Z_\epsilon=Z_0+\epsilon Z'_0
                    =D(\kappa_\epsilon,R|_{\widehat S};t).
$$
The right side denotes evaluation of the ordinary unramified polynomial in dual numbers. If $F_\epsilon=F_0+\epsilon F_1$ is the action of the shell series of $p$ on this family, the shell test gives a Laurent polynomial $P_\epsilon=Z_\epsilon F_\epsilon$. These identities are on compact invariants, of finite dimension. They apply by evaluation of regular compact-picture matrices on the dual numbers. Thus
$$
 F_1=\frac{P_1}{Z_0}-\frac{Z'_0}{Z_0}\,F_0 .                          \tag{8}
$$
For $v=v_0+\epsilon v_1\in Y$ the constant coefficient $v_0$ belongs to $\bar Y$. In the identity
$$
 F_\epsilon v=F_0v_0+\epsilon(F_0v_1+F_1v_0)
$$
both terms involving $F_0$ directly are cleared by $Z_0$. The first term in (8) is cleared by the same polynomial. In the second term we need only $F_0 v_0$ on $\bar Y$ and there it is cleared by $Z_1$ if the space is nonzero. The logarithmic derivative $Z'_0/Z_0$ has at most simple poles, even for repeated eigenvalues, since the polynomial is a product of unramified weight factors.

Thus the case $\bar Y=0$ is finished. Assume $\bar Y\ne0$. Then $Z_1\mid Z_0$. Indeed apply fact 1 within $M$ using the positive normal exponent of $\kappa$ relative to $Q$ after subtracting the central shift. This writes the nilpotent of $\tau$ as $e$ plus a positive radical component. Conjugating by the contracting central cocharacter of $\widehat S$ in $\widehat M$ and passing to the limit gives $e$, while preserving $r$. Kernel dimensions can only increase at this limit on each inertia-fixed Frobenius eigenspace. This proves the divisibility.

It remains only to prove that if at some $a\ne0$ the multiplicities of $1-at$ in $Z_0,Z_1,D$ are the **same positive integer**, the logarithmic derivative is regular at $t=a^{-1}$. Indeed at all other potential poles of the second term in (8), the gap from $Z_1$ to $D$ supplies the extra order.

**Simultaneous comparison of two faces.** Obtain (6) from the outer chamber. The wall of $\lambda$ is the only interior wall between $H$ and $sH$. Project $\mathfrak u_H$ onto the Levi of the $\lambda$-wall. Its image lies in the positive radical for the inner chamber $C$ within this Levi. Apply fact 2 to remove that projection. The exponentials used have roots positive at $H$ and zero at $\lambda$, so they belong to the $H$-radical and preserve (6). No remaining off-$S$ component vanishes on $\lambda$. A root positive at $H$ cannot now be negative at $sH$, since its wall would cross the intervening arc. We now have
$$
                    N=e+y,\qquad y\in\mathfrak u_H,\qquad
                    N\in\operatorname{Lie}(\widehat P_{sH}).
$$
Consequently $N$ acts as $e$ on $R$ and preserves $sR$. On $sR$ its action is that of its projection to the other Levi $\widehat T_{sH}$ since the other radical kills that face.

At the eigenvalue $a$ on inertia invariants the kernel on $sR$ has dimension at least the multiplicity in $Z_1$. To see this, transport $\tau$ to the other Levi by $s$. Its support is again $(S,\kappa)$ since $s$ stabilizes the datum. After conjugation in that Levi its infinitesimal parameter is $r$ and its inverse polynomial on $sR$ is $Z_1$. The raising nilpotent of the transported $\tau$ belongs to the open orbit in the degree-one space of the other Levi for $r$, by fact 1 since the shift is central there. Kernel ranks on $sR$ at a fixed Frobenius eigenvalue are minimal on this open orbit. Indeed the parameter centralizer preserves the eigenspace and the constant rank on that orbit attains the generic maximum of the operator rank. The projected $N$ lies in the same degree-one space. This proves the lower bound.

Under the equality of the three multiplicities, the ambient kernel at $a$ is already exhausted by the kernel on $R$, and must also be exhausted by the kernel on $sR$. In particular the entire $e$-kernel at $a$ on $R$ belongs to $R\cap sR$. This is a sum-of-weights condition. Both faces are sums of whole weight spaces, and $e$ and $r$ preserve the connected central weights of $\widehat S$. Every weight in the intersection is annihilated by $b-sb$. This difference is a nonzero vector perpendicular to $\lambda$ in the plane $E$. By §4 it spans the infinitesimal direction $\ell$ over $\mathbb C$. All factors of $Z_0$ with eigenvalue $a$ therefore have zero derivative under that twist. This proves the claimed regularity, and (8) proves (1) for $Y$. Smooth coefficients of a subrepresentation of the target of (4) lift by extension of functionals and compact averaging. All computations on compact invariants thus give the stated conclusion for every smooth coefficient.

## 7. Scope

The argument works directly in the plane of relative parabolics. The placement of nilpotents in §3 and the simultaneous comparison in §6 require the full infinitesimal Weil parameter hypothesis. The argument treats stabilizer collisions of length at most two. Neither the sector bound nor the length bound extends by this reasoning to support of arbitrary corank. In particular the argument gives no full solution of Conjecture 1.5.

In particular, for split semisimple rank at most two there is no need for the separate principal-block hypothesis under the inputs used here and in Proposition 5.7. For rank three that additional comparison is used for toral support of corank three. See Corollary F.3. The [enumeration](verify_planes.py) and [five kernel certificates](lean/Planes.lean) reproduce the table in §4.
