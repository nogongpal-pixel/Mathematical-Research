# Local comparison estimates for the quartic K3 boundary

This is a mathematical supplement to §§1–7 of the [revised manuscript](../../K3-midpoint-v2.pdf). It explains how the row estimates apply to the actual minimizing cells of a single symmetric comparison weight. It uses the continuous transport results cited below. These estimates remain to be formalized in Lean.

Take $h=1/k$, with $k$ even and sufficiently large. Work in half-cost units, with $g=f_\infty/2$, so the continuous cost is $x\cdot y+g(x)$. Write area in the two free barycentric coordinates on each triangle. Its total is 2. Constants below are independent of $h$. A subscript on a constant permits dependence on a fixed cutoff or annulus.

## 1. Continuous contacts and charts

The sources are [Berglund et al., arXiv:2612.10751v1](https://arxiv.org/abs/2612.10751v1), denoted by [1], and [Andreasson et al., arXiv:2403.01620v2](https://arxiv.org/abs/2403.01620v2), denoted by [2]. Numbered formulas without a source label refer to the midpoint manuscript.

By [1, Theorems 2.4 and 5.2] the weights normalized by minimum zero are symmetric, and their extensions converge uniformly to $f_\infty$. Equations (5.10)–(5.14) of [1] identify the two simplex boundaries by $m=4x-\mathbf1,\ n=-\bar y$, with pairing $1-4x\cdot y$ and conjugate potentials $\varphi=4g$, $\psi=\varphi^c$. The contact plan has both uniform probability marginals. The reverse contact map transports in the other direction by [1, Corollary 5.5, (5.15)]. Thus (2.1) of [2] holds, with constant coordinate densities. The regular charts and their metric representatives are those of [2, §1, pp. 5–6]. Theorem 2.2(i),(ii) of [2] gives strict convexity and smoothness there.

Here is a direct way to get the homeomorphism needed from [2, Theorem B]. It bypasses a difficulty with the stabilizer observation preceding Lemma 3.1 of [2]. In barycentric coordinates $(0,1/2,1/4,1/4)$ admits an extra transposition of intermediate coordinates even though both extreme sets are singletons.

* Each contact satisfies $(x_i-x_j)(y_i-y_j)\le0$ by swapping two coordinates. Fix a maximal index $i$ of $x$. If $y_i>0$, choose $j$ with $y_j=0$. Then $x_j=x_i$, so swapping $i,j$ in $y$ yields another contact. There is an index $\ell$ minimizing $x$ and maximizing $y$ by the weak ordering. This index is distinct from $i,j$.
* Both contacts lie in the closed small star $T_\ell$. In the affine chart of this star, $\psi(n)-\langle m,n\rangle$ is the strictly convex representative of $\psi$ plus an affine function, since $x_\ell=0$. Indeed $x\cdot y=y_p+\sum_{q\ne\ell,p} x_q(y_q-y_p)$ for $p\ne\ell$, and the representative is $\psi(n)-\langle m_p,n\rangle$. The chart domain is convex up to its boundary. In difference coordinates $z_q=y_q-y_p$, $y_p=\max(0,-z_q:q\ne\ell,p)$ and the inequalities $y_\ell\ge y_p,y_q$ are convex constraints. Strict convexity on the closure follows by taking the midpoint form of the power lower bound (1.2) or (1.3) of [2, Theorems 1.1 and 2.2(i)] and passing to the closure by continuity. Distinct minimizers are impossible.
* Hence every contact has $y_i=0$. On the closed facet $y_i=0$, strict convexity of $\psi$ in facet coordinates gives uniqueness by the same closure argument. Interchanging the two conjugates gives uniqueness in the other direction. Existence follows from compactness and conjugacy at every point. The closed contact relation is now the graph of a homeomorphism with continuous inverse. Its equivariance, in both directions, gives $x_i=x_j$ if and only if $y_i=y_j$. Distinct entries are therefore strictly oppositely ordered.

With $i\ne j$ and $\ell$ ranging over the remaining indices, at a unique maximum $x_i$ use $X_\ell=x_\ell-x_j,\ P_\ell=-y_\ell,\ U=g+x_j$. At a unique zero $x_i$ use $X_\ell=-x_\ell,\ P_\ell=y_\ell-y_j,\ U=g$. In both pairs of charts the cost equals $U-X\cdot P$ up to a function of the target, and the relevant critical condition is $P=\nabla U$. These are affine rescalings of the regular charts just cited. For instance $4U=\varphi-\langle m,n_j\rangle+1$ in the first chart. In a difference chart the discarded coordinate is recovered as the maximum of zero and two negative differences. On each face this gives an integer affine inverse with absolute determinant one in free coordinates. In particular the source mesh is the full local $h\mathbb Z^2$, even across seams. The smooth conjugate chart gives a smooth inverse to the gradient. The Hessian is positive definite by convexity and invertibility, and has determinant one by area preservation. Fixed compact subcharts have uniform upper and lower eigenvalue bounds and bounded derivatives of every fixed order. The only points without either chart are the six midpoints.

We will use the following localization fact repeatedly. For any grid functions converging uniformly on the grid to $g$, their minimizing pairs approach the continuous graph uniformly. Otherwise take a converging subsequence of contrary pairs. Approximate each fixed source competitor by grid points, using rounding on a face, and pass to the limit in its inequality. This puts the limit pair on the graph, a contradiction. In particular smaller compact patches with a fixed buffer exclude all outside competitors whenever the corresponding continuous inverse image lies strictly inside the larger patch. This statement works for both projections of the graph.

## 2. The half-disk and its harmonic part

At the chosen midpoint use the coordinates $(u,s),(v,t)$ of §2. The dot product gives exactly
$$
 x\cdot y+g(x)=|v|/2+F(u,s)-sv-u(t+|v|),\qquad F=g+u/2 .
$$
For a continuous contact on this half-patch put $a=t+|v|$. Comparing two source points against each other's contacts bounds their $F$-increment between the two linear increments with slopes $(a,v)$. Continuity of the contact map gives these derivatives continuously up to the edge, with the inward derivative in $u$. On $u=0$, equality of coordinates 3 and 4 forces $t=0$. The function $s\mapsto v$ there is increasing by the comparison inequalities and injective by uniqueness of the inverse. At $u>0$ the Hessian of $F$ is positive definite of determinant one, since the source coordinates are area preserving and the correction is affine. In particular $F_{ss}>0$.

Choose a small $s$-interval centered at zero. Its two endpoints have $v$-values straddling a fixed smaller interval, first at $u=0$ and then uniformly for small $u$. The unique inverse $s=s(u,v)$ is continuous by compactness. The minimum $W=F-sv$ over this interval has $W_v=-s,\ W_u=a$, by the minimum inequalities at the two minimizers. In the interior,
$$
 W_{vv}=-1/F_{ss},\qquad W_{uu}=F_{uu}-F_{us}^2/F_{ss}=1/F_{ss}.
$$
In particular $W$ is harmonic, is even in $v$, and has inward derivative $|v|$ on the flat side.

For the continuous kernel $G$ of §3, the subtractions cancel the Taylor terms through second order at zero frequency, uniformly on compact half-disks also after a first derivative. At infinity the first derivatives have integrable bounds $C/\xi^2$. The exponential permits two differentiations on compact interior sets and the two second derivatives cancel. At the boundary the inward derivative is
$$
 \frac{2}{\pi}\int_0^\infty\frac{1-\cos(v\xi)}{\xi^2}\,d\xi=|v|.
$$
One direct evaluation inserts $\xi^{-2}=\int_0^\infty t e^{-t\xi}\,dt$, uses Tonelli, and integrates $v^2/(t^2+v^2)$ in $t$, treating $v=0$ separately. Thus $H=W-G$ extends evenly as a smooth harmonic function across the flat side. Indeed the value and the first derivatives are continuous after reflection and integration by parts on $u>\delta$ and its reflection gives zero distributional Laplacian as $\delta\downarrow0$. This includes the origin. Away from the origin $G$ is smooth up to the flat side by the same reflection after subtracting $u|v|$ locally. In particular $G_{uuu}(0,v)=-\partial_{vv}|v|=0$ there.

## 3. Uniform Fourier and cutoff estimates

Use $\lambda=2\operatorname{arsinh}(h\xi/2)$, $b=(1+h^2\xi^2/4)^{-1/2}$, $A_j=b e^{-j\lambda}$, and $u=jh$. For fixed $h>0$ the discrete kernel of (3) has two continuous $v$-derivatives including at $j=0$. At low frequency use its Taylor cancellation and at high frequency use $b\le 2/(h\xi)$. The equalities $\cosh\lambda=1+h^2\xi^2/2$ and $b\sinh\lambda=h\xi$ give (4) by substitution. The quadratic subtraction cancels in the mixed Laplacian and the boundary density before multiplying by $2/\pi$ is $2(1-\cos(v\xi))/(h\xi^2)$. At the origin (3) gives exactly the integral called **K3.Green.value**, with $G(0,0)=0$.

Write $r=h+u+|v|$, $L=\log(1/r)$, and take the initial half-patch small. Before a cutoff is inserted the row potential is $G^h_j+H(jh,v)$. Its curvature from $G^h_j$ is
$$
 \frac2\pi\int_0^\infty (A_j\cos(v\xi)-\mathbf1_{\xi<1})\,\frac{d\xi}{\xi}.
$$
Through $1/r$, replacing $A_j\cos(v\xi)$ by 1 costs $O(1)$ by the bound $C(u\xi+(h^2+v^2)\xi^2)$. Above $1/r$ the integral is bounded as follows.

* For $|v|\ge r/3$ apply the monotone-amplitude Dirichlet estimate to $A_j/\xi$.
* For $h\ge r/3$ integrate $2/(h\xi^2)$.
* For $u\ge r/3$, use $d\lambda=h b\,d\xi$ and $1/\xi\le r$ for the absolute bound $r/(hj)$.

The curvature is therefore $(2/\pi)L+O(1)$. The same argument without $h$ gives the continuous estimate away from the origin, with the $u=0,\ v\ne0$ limit justified by the uniform Dirichlet tail on a neighborhood of $v$.

For the derivative in $v$, truncate the new sine integral with amplitude $A_j$. Its absolute value is bounded by $C/|v|$ by monotonicity when $v\ne0$, and by $1/(hj)$ when $j\ge1$. For $j=0$, subtract $2\mathbf1_{h\xi>1}/(h\xi)$ from $b$. The difference has $L^1$-norm $O(h^{-1})$ by rescaling and the $O((h\xi)^{-3})$ tail. The remaining sine integrals are bounded by $C/h$ uniformly in the truncation by a change of variable and Dirichlet's test. The derivative bounds on the truncations give the local Lipschitz bound $C/r$ on intervals where $r$ is comparable to its central value, even at zero. No pointwise third derivative at $j=v=0$ is needed.

The curvature row difference divided by $h$ has cosine amplitude up to sign and a fixed factor $b e^{-(j+1/2)\lambda}$, since $1-e^{-\lambda}=h\xi e^{-\lambda/2}$. Its integral is bounded by the smaller available bound among $C/|v|$ and $1/(h(j+1/2))$. For the analogous first derivative row difference the amplitude is divided by $\xi$ and one integrates against sine. Split at $1/|v|$, using $|\sin(v\xi)|\le |v|\xi$ below and monotonicity above. The bound is constant, with zero integral at $v=0$. Adding smooth $H$ gives the bounds in (6) for the uncut comparison. The centered second difference of $H$ has error $O(h^2)$, including at row zero by evenness.

### The annular differentiation issue

For the cutoff step, extend the formula $G^h_j$ to real $u\ge0$ by $j=u/h$. Set $D=G^h-G$ and
$$
 d(u,\xi)=b\,e^{-u\lambda/h}-e^{-u\xi}.
$$
For any fixed finite derivative orders $N,p$, $E=\xi\partial_\xi$ satisfies
$$
 |E^N\partial_u^p d|\le C_{N,p}\xi^p\min((h\xi)^2,1).
$$
Indeed write $z=h\xi,\ T=u\xi,\ B(z)=\lambda/z$. For $z\le1$, $b-1$ and $B-1$, including their Euler derivatives, are $O(z^2)$ by even analyticity. Here $B$ is bounded below. Subtract the exponentials using
$$
 e^{-TB}-e^{-T}=-(B-1)T\int_0^1 e^{-T(1+\theta(B-1))}\,d\theta.
$$
Euler derivatives introduce bounded coefficients times polynomials in $T$ absorbed by $e^{-cT}$. For $z\ge1$, $B\le1$, and the positive order Euler derivatives of $\lambda$ are bounded by $C_N\lambda$, directly from $E\lambda=zb$. Differentiating the two terms separately gives the claimed bound. In this range one can retain the factor $e^{-u\lambda/(2h)}$ after absorbing the polynomials. Constants in that stronger bound can depend on the derivative orders.

For $0<\xi<1$ the density of $D$ before multiplying by $2/\pi$ is
$$
 \frac{d(u,\xi)\cos(v\xi)+h^2\xi^2/8}{\xi^3}.
$$
The numerator is $O(h^2\xi^3)$ uniformly on bounded half-patches by the expansions for $b,B$. This bound holds after any fixed positive number of $u,v$-derivatives, using the preceding estimate and the extra frequency factors. Direct absolute integration above 1 now yields
$$
 \|D\|_\infty\le C h^2(1+\log(1/h)),\qquad
 \|D_v\|_\infty\le C h .
$$
For the first inequality integrate $\min(h^2\xi^2,1)/\xi^3$, and for the second replace the denominator by $\xi^2$.

On a fixed compact annulus avoiding the origin, $D$ and any prescribed finite list of its derivatives are $O_{\rm ann}(h^2)$ for sufficiently small $h$. To see this, separate a bounded low-frequency region with a smooth cutoff equal to one near $[0,1]$. On its complement use a smooth dyadic partition with pieces $\xi\asymp R\ge1$, with uniformly bounded Euler derivatives. Where $|v|\ge c>0$, integrate $N$ times by parts against the oscillation on each compactly supported piece. The contribution for $p$ derivatives in $u$ and $q$ in $v$ is at most
$$
 C_N h^2 R^{p+q}(1+R|v|)^{-N}.
$$
Where $u\ge c>0$ and $z\le1$ use the retained $e^{-c'T}$ from the small-$z$ estimate. Where $z\ge1$ use $e^{-u\lambda/(2h)}\le(1+z)^{-u/(2h)}$. For each fixed integer $N\ge1$ this is at most $C_N(1+u\xi)^{-N}$ for small $h$, by Bernoulli's inequality with exponent $u/(2Nh)\ge1$. Hence the same summable bound with $u$ in place of $|v|$ holds. Choose $N>p+q$. Uniform convergence of these differentiated smooth pieces justifies annular derivatives, including one-sided ones at $u=0$. Differentiation of the original unpartitioned integral to high order at that boundary would require justification.

Choose a fixed smooth radial cutoff $\chi$ equal to one near zero. On the transition annulus $W_j=W(jh,v)+\chi D(jh,v)$ differs from $W$ in each of these norms by $O_\chi(h^2)$. For an interior row, centered differences of $\chi D$ are then $O_\chi(h^2)$ by the second derivative bound. At row zero a derivative bound alone of that order would lose one power of $h$. Instead use
$$
 \frac{2(\chi_1D_1-\chi_0D_0)}{h^2}
 =\chi_0\,\frac{2(D_1-D_0)}{h^2}
   +\frac{2(\chi_1-\chi_0)D_1}{h^2}.
$$
The last term is $O_\chi(h^2)$ by radiality. On this annulus $G$ obeys (4) up to $O(h^2)$ by Taylor's theorem, using $G_{uuu}(0,v)=0$, so $D$ obeys the homogeneous equation to this order. Apply the ordinary $v$-product rule to finish. The same Taylor argument applies to $W=G+H$ outside the cutoff. This proves (6) and (7), with a fixed annular buffer for all differences that cross a cutoff edge.

## 4. Choosing a single system of weights and identifying its cells

The order of the choices matters. First take a small outer box $0\le u\le U,\ |v|\le V$ with room for differences. The logarithmic estimates give fixed $0<c_0<C_0$ with $c_0L\le M_j=-W_j''\le C_0 L$, and $L\ge L_*$ as large as needed. The constants in these two-sided bounds can be chosen before the cutoff, because the continuous and uncut estimates have bounded additive errors, and on every subsequently fixed transition annulus the cutoff error in the curvature tends to zero. Choose $L_*$ to dominate the fixed constants in the $h/L$ strip errors below. Larger constants multiplying $h^3$ can later be absorbed by decreasing $h$.

Put $S=-W_v$, $S_j=-W_j'$. They are odd in $v$ and strictly increasing, with $S_j-S(jh,\cdot)=O_\chi(h)$ by the preceding estimates. On $|v|=V$ they coincide, with $\min_{0\le u\le U} S(u,V)>0$. On the resulting common range in $s$, set
$$
 \bar F(jh,s)=\max_{|v|\le V}\big(W_j(v)+sv\big),
 \qquad \bar g=\bar F-jh/2.
$$
The maximizer $c$ satisfies $S_j(c)=s$ in the interior. The identical construction with $W$ recovers $F$ by its defining contact inequality. The two maxima differ by at most $\|D\|_\infty$. If the continuous maximizing point is in an open region where the cutoff vanishes then its first derivative is unchanged, so it is also the comparison maximizer. Consequently the modification is contained in the image of the cutoff support under $(u,v)\mapsto(u,S(u,v))$. This observation permits an arbitrarily small fixed support in source coordinates by shrinking the cutoff. Use disjoint patches at all six midpoints, reflecting across the two sides of each edge. Oddness of $S_j$ and the symmetric construction on the two sides give invariance under the stabilizer of each midpoint, so extension by permutations is well-defined. Set $\bar g=g$ elsewhere. These comparisons converge uniformly on the grids. At the midpoint the maximizing coordinate is zero for both problems. Thus for the full-cost comparison $v_{\rm cmp}=2\bar g$,
$$
 v_{\rm cmp}(m)=f_\infty(m)+2G^h_0(0).
$$

### Nested patches and row intervals

Here are precise choices that avoid assuming in advance that the local minimum wins globally.

1. Choose $s_0>0$ strictly below the common positive endpoint range above and work with rows $0\le j\le\lfloor U/h\rfloor,\ |s|\le s_0$. The permitted horizontal grid is $h(\mathbb Z+j/2)$ because $k$ is even. Choose $0<V_0<V$ so small that $|S(u,v)|<s_0/4$ for $u\le U,\ |v|\le V_0$. This uses continuity and $S(u,0)=0$. For all sufficiently small $h$ one has $|S_j(v)|<s_0/2$ there. Hence the nearest grid values bracketing the continuous row minimizer, and their immediate neighbors, lie strictly inside the horizontal truncation.
2. Choose a fixed target box $|v|<V_1<V_0,\ |t|<T_1$ near zero whose inverse contact image is strictly inside the outer source rectangle and its reflected copy. For sufficiently small $h$, localization excludes every other site. When $t>0$, exchanging coordinates 3 and 4 strictly improves the cost of every wrong-side site. At $t=0$ reflection preserves the cost. Thus the minimum over the displayed rows computes the global minimum on this target box. Conversely, by choosing an inner source rectangle sufficiently small, all winning targets of sites there lie strictly inside this target box. The choices use only continuous contacts, so the support of the cutoff can subsequently be taken inside this inner rectangle.
3. We verify below that for an inner site the **entire predicted strip** is contained in the target box. This is needed for the reverse inclusion, since exclusion of far competitors was proved only for targets in the box.

For $|v|\le V_0$ let $P_j$ be the minimum of $\bar F(jh,s_i)-s_i v$ on the truncated row, and $e_j=P_j-W_j$. The inverse $T_j=S_j^{-1}$ is the derivative of $\bar F$ in $s$, by differentiating the maximum at its unique stationary point. Hence consecutive costs switch at $h^{-1}\int_{s_i}^{s_i+h}T_j(s)\,ds$, giving (10). These thresholds strictly increase, so adjacent comparisons characterize the row winner. For a site centered at $c=T_j(s_i)$ let $J$ be its interval between thresholds.

The lower curvature bound first gives $O(h)$ distances in $v$ for increments of $s$ of size $O(h)$. Since $r\ge h$, the corresponding $r$'s are comparable in both directions, and the $L$'s differ by a bounded amount. The same argument applies to overlapping neighboring rows by comparing each center with an overlap point. Reusing the curvature bounds yields $T_j'\asymp 1/L$ on each such interval. Integrating these inequalities in (10) puts the two endpoints at distances $\asymp h/L$ on opposite sides of $c$. For $v\in J$,
$$
 e_j(v)=\int_c^v(v-z) M_j(z)\,dz,\qquad
 0\le e_j(v)\le C h^2/L .
$$
This proves (11) with constants determined by the two-sided curvature bounds. For intervals intersecting the edge of the chosen $v$-range, use the larger buffered range to compute the endpoints.

Define $a_j=(P_{j+1}-P_j)/h$. In the interior the gap $a_j-a_{j-1}$ equals $hM_j+O_\chi(h^3)+O(h/L)$. At the bottom $a_0-|v|=hM_0/2+O_\chi(h^3)+O(h/L)$. These follow by substituting (7) and (11), including their signs. For the choices above all these gaps are positive and comparable to $hL$. Since the cost difference of successive rows is $h(a_j-a)$, an interior row wins exactly on $[a_{j-1},a_j]$. Row zero wins on $[|v|,a_0]$ in the nonnegative half. These are comparisons against all rows of the truncation, including the final one.

Now shrink the inner source rectangle if needed. The bound $S_j'\ge c_0 L_*$ and $S_j(0)=0$ put $J$ inside $|v|<V_1$ for all its sites once $h$ is small. The entire upper boundary of a predicted strip satisfies
$$
 0\le a_j-|v|\le C\sum_{\ell=0}^j h\log(1/((\ell+1)h))
 \le C\int_0^{(j+1)h}\log(1/z)\,dz .
$$
The integral tends to zero with the upper endpoint. Take the inner $u$-bound small enough to put this below $T_1$. The constant used here depends only on the two-sided curvature bounds once the $O_\chi(h^3)$ terms have been absorbed. Thus the choices in steps 1–3 are compatible with fixing an even smaller cutoff afterward. In particular both inclusions hold for the predicted and true comparison cells. The area element is $dv\,da=dv\,dt$ on each sign patch. Integrating the width over $J$ gives the one-sided area, comparable to $h^2$. Row zero is counted on both sides.

## 5. Fluxes including short overlaps

For row $j$ put $\omega=1$ in the interior and $\omega=1/2$ at zero. The pointwise strip height just proved is exactly
$$
 \omega h M_j+\sum_{\ell\ge0,\ |\ell-j|=1}(e_\ell-e_j)/h+O_\chi(h^3).
$$
At the bottom the source $2|v|/h$ contributes $|v|$, which cancels the lower boundary. Integrate over $J$, using $\int_J M_j=S_j(\sup J)-S_j(\inf J)$. Since $|J|\le Ch$ and $0\le h^2-a_h\le h^4$, $a_h=h^2/(1+h^2)$, this gives (12) with error $O_\chi(h^4)$. For each neighboring row partition $J$ by intersections with its winning intervals. Their interiors are disjoint and they cover $J$ up to endpoints. The integrals on each overlap give opposite signed transfers in the two cells.

For the horizontal estimate, throughout the neighboring $s$-intervals,
$$
 |T'_j(s)-T'_j(t)|\le C\,|s-t|/(r L^3).
$$
Indeed $T'_j=1/(M_j\circ T_j)$, both denominators are $\gtrsim L$, and the Lipschitz bounds for $M_j,T_j$ are $C/r,C/L$, respectively. This proves the needed Taylor remainder even across $v=0$. Apply the first order expansion at $s_i+h/2$ in (10). Its linear term averages to zero, so $b_{i+1/2}$ is within $Ch^2/(rL^3)$ of $T_j(s_i+h/2)$. Applying $S_j$ and multiplying by $\omega h$ gives (13). The horizontal transfer to the right is exactly $\omega h(S_j(b_{i+1/2})-s_i-h/2)$, and the left contribution is the negative of the right transfer of the preceding site. A switch at $v=0$ has $s_i=-h/2$ by symmetry and strict increase, so that transfer vanishes.

For two overlapping rows with centers $c,d$ let $M=M_j(c)$. The estimates give $|c-d|\le Ch/L$ and $|M_\ell(d)-M|\le Ch/r$. Expanding the threshold averages around the two centers gives endpoints $c\pm h/(2M)$ and $d\pm h/(2M)$ with errors at most $E=Ch^2/(rL^2)$. Here changing $1/M_\ell(d)$ to $1/M$ costs at most $Ch/(rL^2)$ before multiplication by $h$. On the overlap the preceding integral for $e$ gives both quadratic approximations with common curvature $M$ and error at most $D=Ch^3/(rL^2)$, since the curvature differs from $M$ by at most $Ch/r$ over the relevant segments.

If $I=[p,q]$ is the overlap then $|p+q-c-d|\le2E$ by taking a maximum and minimum of the two endpoint pairs. Integrating the difference of the two quadratic polynomials gives exactly $(q-p)M(c-d)(p+q-c-d)/2$. Thus
$$
 \left|h^{-1}\int_I(e_\ell-e_j)\right|
 \le (|I|/h)(2D+|M|\,|c-d|E)
 \le C\,(|I|/h)\,h^3/(rL^2).
$$
This retains the length factor even at a vanishing overlap. Each row has boundedly many such neighbors since overlapping intervals have comparable lengths and disjoint interiors within each neighboring row.

## 6. Regular cells and patching

Suppose a compact regular source set has an open buffer where $\bar g=g$. Use a finite cover by the charts of §1 above with convex smaller source neighborhoods and compactly contained target neighborhoods. Let $H_X=D^2U(X)$, $p_X=\nabla U(X)$, $P=p_X+hq$. At each point use the four axial lattice neighbors first. Their inequalities imply $|q|\le C$, and hence all the predicted points lie in the target chart for small $h$. Farther competitors in the convex chart at distance $h|n|$ have cost excess at least $c h^2|n|^2-Ch^2|n|$, so only a fixed finite list of normals is needed. Competitors outside the chart have a uniform positive gap at continuous contacts by uniqueness and compactness, preserved for $P=p_X+O(h)$ by uniform convergence. Conversely localization puts every actual winning point in the chart. The axial inequalities therefore apply in both directions. A disk $|q|\le c'$ satisfies every inequality by the same strong convexity lower bound.

For the finite list Taylor expansion gives (15) uniformly. Retain a symmetric list large enough to contain every possible active normal for the full leading quadratic model. Remove positive integer multiples of shorter collinear vectors. Their bounds divided by the multiplicity exceed the primitive bound by a uniform positive amount at leading order and remain redundant. In particular no duplicate oriented normal remains. For $h=0$ the polygon is $H_X$ applied to the Dirichlet cell of $\mathbb Z^2$ in the norm from $H_X$. These cells tile by integer translates up to null boundaries because each point has a nearest lattice point and ties are contained in countably many lines. Integration over a unit fundamental square gives area one before applying $H_X$, and $\det H_X=1$.

For clarity, write $P(b)=\{q:n\cdot q\le b_n\}$ for this fixed finite list. In a uniform neighborhood of the leading bounds the polygons contain a fixed disk and are uniformly bounded. Opposite parallel constraints have positive separation there. At $n\cdot q=t$ near $b_n$, the other nonparallel constraints on the line coordinate yield an upper endpoint equal to a minimum of affine forms in $t,b$ and a lower endpoint equal to a maximum. Both lists are nonempty by the axial bounds. The positive part of the difference is uniformly Lipschitz, even for a disappearing edge. Integrating this length in $t$ with factor $1/|n|$ gives the area change when only $b_n$ varies. Varying coordinates one at a time consequently gives
$$
 |P(b+\Delta)|=|P(b)|+\sum_n\ell_n(b)\Delta_n/|n|+O(|\Delta|^2).
$$
Central symmetry at the leading bounds pairs equal lengths for $n,-n$, while the cubic perturbations in (15) change sign. The $O(h)$ area term vanishes, proving $A_x=h^2+O(h^4)$ on rescaling. The polygons have diameter $O(h)$ and contain disks of radius $ch$ centered at $p_X$. These conclusions hold for every cell meeting a sufficiently small fixed regular target disk and its neighbors, by twice applying localization inside buffered subcharts.

Finally choose a smooth source cutoff $\eta$ supported strictly inside the inner patches and equal to one on a neighborhood of all modifications. Use the row comparison on a larger buffer. On this buffer put $R_x=A_x-a_h=\sum_z Q_{xz}+b_x^{\rm loc}$ as above, with both halves included for row zero. Apply (16) away from the modification buffer. Set $\widehat Q_{xz}=(\eta_x+\eta_z)Q_{xz}/2$ wherever a cutoff can be nonzero, and zero elsewhere. At a site in the buffer the exact remainder is
$$
 R_x-\sum_z\widehat Q_{xz}
 =\eta_x b_x^{\rm loc}+(1-\eta_x)R_x+
    \tfrac12\sum_z(\eta_x-\eta_z)Q_{xz}.
$$
The middle term is $O(h^4)$ wherever it is present, by the positive separation from the modified region. Horizontal neighbor spacing is $h$. For adjacent rows use the common overlap point and $|S_{\ell}-S_j|\le Ch$ to bound the $s$-distance by $Ch$. Thus no transfer jumps across the fixed buffer. On a cutoff transition, $r$ is bounded below uniformly, since $S_j\to S$ uniformly and $S(0,0)=0$. Each summand in the last term is $O(h)O(h^3)$ and there are boundedly many. Outside the buffer (16) applies directly. This yields (17) and $A_x\asymp h^2$ everywhere.

The balanced source $b=(1/3,1/3,1/3,0)$ is regular and maps to the opposite vertex. By [1, Proposition 2.7 and Theorem 5.2], balanced lattice sites $b_h$ approaching $b$ have $f_k(b_h)=0$ and $g(b)=0$. This smooth minimum and $|b_h-b|=O(h)$ imply $|\bar g(b_h)|=O(h^2)$. The unfolded regular chart there has precisely the polygon bounds just proved. All comparison weights are symmetric, so the null-ties result applies as in **K3.noTies_of_symmetric**. In the terminology of **K3.Diagram**, these arguments supply the local data for the midpoint value, anchor, area bounds and residual split. The separate graph and energy argument is still required for the refinement, flow costs, Poincaré bound and probes. Neither supplement constructs those data in the Lean kernel.
 The [energy argument](Energy.md) handles the refinement, flow costs, Poincaré bound and probes.

**Model ID:** GPT-6 (exact ID unavailable)
