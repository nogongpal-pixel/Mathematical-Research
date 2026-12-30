# Building a comparison diagram from local cell estimates

This supplement gives the mathematical construction in §§8–11 of the [revised manuscript](../../K3-midpoint-v2.pdf) assuming the [local estimates for the actual minimizing cells](LocalCells.md). The corresponding existence proof in Lean remains open.

Fix a sufficiently large even degree, write $h=1/k$, $g_h=f_k/2$ and let $\bar g$ be a permutation-invariant comparison in half-cost units. Use the following local conclusions of §§1–7, with constants independent of degree.

* The midpoint value is $\bar g(m)=a/2+G_0^h(0)$, with fixed $a$. Near $b=(1/3,1/3,1/3,0)$, the comparison agrees with a smooth potential vanishing to second order at $b$.
* Its full cell areas satisfy $A_x\asymp h^2$. The row descriptions of §5 hold in fixed buffered neighborhoods on both sides of every midpoint. In particular, the winning row and its actual cell boundaries are given by the affine comparisons there, $|J|\asymp h/L$, and the heights of the winning strips are $\asymp hL$, including the half-height convention at row zero. Use (6) and (10)–(14) throughout the local row region and (16) away from the modification, with room for the cutoffs of §7.
* In the regular chart around the target of $b$, the lifted comparison cells are convex polygons of diameter $O(h)$, containing disks of radius $ch$ about their centers $p_x=\nabla U(X_x)$. The source chart is convex with $D^2U\ge cI$. These conclusions are only needed for cells meeting a smaller fixed target disk and their neighbors.

Take any enumeration of the sites and $v=2\bar g$. The Lean coordinates divide integral sites by $k$. In each face, pulling back two-dimensional Hausdorff measure to the complete affine plane chart gives a translation-invariant measure, locally finite and positive on open sets by bi-Lipschitz equivalence. It is a constant multiple of Lebesgue measure. Permutation symmetry and normalization give mass $1/4$ on a triangle of area $1/2$, so $2\mu$ is exactly the area used here. Seams are null. Symmetry gives `NoTies` as in `K3.noTies_of_symmetric`. Thus
$$
 d_x=(f_k(x)-v_x)/2=g_h(x)-\bar g(x),\qquad
 R_x=2(\mu(C_x^0)-\mu(C_x^1))=A_x-a_h,
 \quad a_h=\frac{h^2}{1+h^2}.
$$
Here superscripts 0 and 1 denote comparison and true cells. Choose any most balanced site $b_h$ on the face of $b$. Its distance from $b$ is $O(h)$, so $|v(b_h)/2|=O(h^2)$.

## The coarse and fine graphs

On a target face $y_i=0$, only sites with maximal $x_i$ can minimize in its relative interior. Otherwise exchanging $i$ with a larger coordinate strictly improves the cost. Each eligible site has positive area in this face for both diagrams. Its full area is positive and the permutations fixing the site act transitively on its eligible faces. Use the first chart of §1. Slopes $X_x$ are distinct because $x_j=\max(0,-X_1,-X_2)$ there. The support plane formula is
$$
 V_s(P)=\max_x(X_x\cdot P-d_{s,x}),\quad
 d_{0,x}=\bar g(x)+x_j,\quad d_{1,x}=g_h(x)+x_j.
$$
Use **one** oriented coarse edge per positive-length comparison interface in the relative interior of each target face, with conductance $w_e=\ell_e/|X_x-X_z|$. Keep distinct faces separate. A pair has at most one full interface per face by convexity. Three planes cannot tie along an interval of maximizers since then one plane is a convex combination of the other two and cannot win an open cell.

On each closed face triangle $\Omega$ take
$$
 U_s(X)=\max_{P\in\Omega}(X\cdot P-V_s(P)),\qquad D=U_1-U_0.
$$
These are polyhedral conjugates. The maximizing set $K_s(X)=\partial U_s(X)$ is the convex hull of the maximizing subdivision vertices, hence exactly the set of maximizers. At $X_x$, $U_s=d_{s,x}$, $D=d_x$, and $K_s=C_x^s$ on this face. Elsewhere the area of $K_s$ is zero, since a positive-area set would contain an interior differentiability point of $V_s$ with gradient $X$.

Overlay the two planar linearity subdivisions in the **X-plane**, splitting at intersections and endpoints of overlaps. All $X_x$ are vertices because their subgradients have interior. Use disjoint copies of these finite vertex sets across faces. For each finite edge $[X,Y]$ let $\tau=(Y-X)/|Y-X|$. The support face of $K_s(X)$ normal to $\tau$ equals $K_s$ in the open edge, by maximizing the finite affine list first at $X$ and then in direction $\tau$. Its length $\mu_s$ is therefore the same from either endpoint. Give the fine edge conductance $(\mu_0+\mu_1)/|X-Y|$, omitting edges with zero numerator. On every infinite ray $D$ is affine and bounded by $\sup_\Omega |V_1-V_0|$, so its slope is zero. No ray is needed in the graph.

At each vertex use the outgoing directions in counterclockwise order as the common fan. Take `fan.a` from $K_0$ and `fan.b` from $K_1$. In direction $\tau$ the oriented edge of polygon $s$ is $\mu_s J\tau$, where $J$ rotates by $+\pi/2$. Insert zero vectors for exposed points. A segment is traversed in both directions and a singleton stays fixed. This gives parallel edges even at inserted crossings. With $p_s$ the support value, $\det(q,J\tau)=q\cdot\tau$ gives the exact local identity
$$
 \mathrm{out}(X)=\sum_\tau(\mu_0+\mu_1)(p_0-p_1)
 =\sum_Y w^*_{XY}(D(X)-D(Y))=\mathrm{lap}\,D(X).
$$
The sign follows from $\partial_\tau D=p_1-p_0$. The signed area difference is $|K_0|-|K_1|$. Summing its product with $D$ over all copies yields $\sum_x d_xR_x$, including zero contributions at extra vertices. This verifies `localFlux` and `pairing` with no interpolation hypothesis on the true cells.

For the edge $x\to z$ and any $X$ strictly between $X_x,X_z$, $K_0(X)$ equals the entire common interface. Indeed a common maximizer attains the convex combination of the two maxima and equality forces maximization at both endpoints. Hence the segment is a chain of fine edges with $\mu_0=\ell_e$. Two different such segments cannot share an interior subsegment, since the common positive-length maximizing interval would force three active planes. Orient each chain consistently and use its fine edges as `pieces`. The jumps telescope and
$$
 w_e\sum_{j\in\mathrm{pieces}(e)}1/w^*_j
 \le (\ell_e/|X_x-X_z|)\sum_j |j|/\ell_e=1.
$$
Here $|j|$ is planar edge length. Other fine edges need no assignment.

## The mean and exact flow bookkeeping

Let $d(y)=d_x$ on comparison cells and use its area average. Each face average is the same by symmetry. The distributional Laplacian of $V_0$ inside the face has mass $\sum_e\ell_e|X_x-X_z|$. The polygonal divergence theorem bounds this by the face perimeter times the uniform slope bound. Thus Cauchy–Schwarz bounds the sum of facewise variations $\sum_e\ell_e|d_x-d_z|$ by $C\sqrt{E}$. The triangle BV Poincaré inequality and $A_x\gtrsim h^2$ give the required `poincare` inequality.

All fluxes below are **outward positive**. Add their signed contributions to the chosen edge orientations. In another area-preserving affine chart the ratio of interface length to the norm of the half-cost difference gradient is unchanged. This follows by applying the coordinate matrix to a unit tangent and its inverse transpose to the normal. For several portions of one coarse edge use
$$
 (\sum q_j)^2/w_e\le\sum q_j^2/w_j,\qquad \sum w_j\le w_e.
$$
Use disjoint portions for each flow separately. Conversely a flux across several faces can be divided in proportion to their portion weights. Keep a single dual chain for each face edge, even if several portions carry flux.

A seam between faces may carry a transfer without an interior face edge. Use the labels obtained from the one-sided face interiors. Two eligible planes cannot agree along a side segment, since then one would lose throughout the face interior despite having a positive-area cell. The two adjacent labels are exchanged by the corresponding transposition, since it fixes the seam pointwise and interchanges the two face interiors. This holds on each open subsegment away from the finitely many changes of adjacent labels. Equal labels require no transfer. For different labels $d_x=d_z$. Add a dummy coarse edge with empty `pieces` and any positive conductance, e.g. the local portion weight used for the estimate below. Telescoping and capacity hold with zero sums and energy is unchanged. This preserves **vertexwise** divergence. Simply dropping a nonzero flux because its jump is zero need not preserve that divergence.

## The residual

Use (12) separately on each side. Orient horizontal transfers to the right with the signed value (13) before taking absolute values. For adjacent rows use $h^{-1}\int_I(e_l-e_j)$ outward from row $j$ into row $l$. Sum both sides at row zero, including both half-height horizontal terms. Multiply transfers by the endpoint average of the cutoff in §7. In the transition annulus this changes each sum relative to its cutoff multiple by $O(h)O(h^3)=O(h^4)$, with bounded valence. There (16) holds and outside the cutoff (16) suffices. Hence set $\mathrm{rem}_x=R_x-\mathrm{div}(\mathrm{corr})_x$, obtaining $|\mathrm{rem}_x|\le Ch^4$ at every vertex.

In $(v,a)$ coordinates the horizontal interface has constant $v$, height $\asymp hL$ and gradient jump $h$, so $w_H\asymp L$. At $v=0$ this is a seam with $d_x=d_z$. A vertical transfer uses a row interface projecting onto $I$, with absolute cost derivative $h$ in $a$, hence $w_V=|I|/h$. Row-zero contributions from opposite sides have disjoint interiors. In a dyadic shell $R\le h+jh+|c_{ji}|<2R$, put $L_R=\log(1/R)$. There are $O(R^2L_R/h^2)$ sites by integrating $S_j'=M_j$ and counting rows. The vertical weights at a site sum to $O(1/L_R)$ by the interval partition. By (13)–(14) the cost per site is $O(h^6/(R^2L_R^5))$, so the shell costs $O(h^4/L_R^4)$. The sum is $O(h^4)$.

## The two probes

For the midpoint use **one** side only. Integrate $Z=\zeta(q)q/(\pi|q|^2)$ outward on the interfaces of the rectangles of §10, with $q=(v,u)$. Use a fixed compactly supported radial cutoff equal to one near zero. The bottom has zero normal flux away from zero. The midpoint interval contains zero in its interior by symmetry and (10). Excising a small half-disk gives
$$
 \mathrm{div}(\mathrm{flow})_x=\mathbf1_{x=m}+\beta_x,\qquad
 \beta_x=\int_{T_x}\nabla\zeta(q)\cdot q/(\pi |q|^2)\,dq .
$$
Set the sink **equal** to $\beta_x$, zero elsewhere. Its sum is $-1$ and its size is $O(h^2)$ since its support avoids zero. Each rectangle interface corresponds to the actual row interface with the same neighboring labels. Restrict to the rectangles meeting the support and their neighbors. The fixed buffer and vanishing diameters put all such rectangles inside the row chart, so no artificial outer boundary contributes. Side fluxes are $O(h/R)$, using the angular integral for $R\asymp h$, and inter-row fluxes are $O(|I|/R)$ since their height is at least $h/2$. The preceding weights give cost $O(h^2/(R^2L_R))$ per site, thus $O(1)$ per shell.

For $b_h$ use the actual lifted cells in the regular chart and the same field centered at $p_{b_h}$, with $2\pi$ in place of $\pi$. The interior disk permits full-circle excision. Use the same signed sink integral on each polygon, again $O(h^2)$. For a shared portion of length $\ell$, strong convexity and the center bounds give $|X_x-X_z|\le Ch$, so its conductance is at least $\ell/(Ch)$, with dummy edges at seams when needed. Every interface is at distance at least $ch$ from the source. With $R\asymp h+\mathrm{distance}$, its flux is $O(\ell/R)$. Convexity bounds each perimeter by $Ch$, giving cost $O(h^2/R^2)$ per cell. Disjoint interiors and the area lower bound give $O(R^2/h^2)$ cells per shell. Both probes therefore cost $O(\log(1/h))$.

A single larger nonnegative constant works in every field of `K3.Diagram`. For the exact types of the input data and the implications already proved in Lean, see the [declarations](../audit/statements.log).

**Model ID:** GPT-6 (exact ID unavailable)
