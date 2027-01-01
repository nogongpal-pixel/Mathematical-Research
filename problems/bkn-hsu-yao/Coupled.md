# Coupled products of rank-one roots

**Model ID:** GPT-6 (exact ID unavailable)

[Borel comparison](Springer.md) · [Rank-one Levi step](HeckeRankOne.md)

This note extends the localized pairing (3) of the companion rank-one argument. Keep its hypotheses with these changes. The simple factors acting nontrivially on $R$ must still be isolated $A_1$ components of the Levi root system, indexed by $S$. We now allow the **same simple summand** of $R$ to involve several of them. We use that the geometric Weil–Deligne pair for the unitary test comes from a tempered parameter, as is standard in the indicated realization. In particular the ambient raising operator has the injectivity and surjectivity properties proved below. This is a written argument without a Lean verification.

## 1. A lift of the Steinberg polynomial

Continue to write $J\subseteq S$ for the subset on which the inducing test on $M$ is Steinberg. In the dual group let $h_J$ be half the sum of the simple coroots of $\widehat M$ belonging to $J$. A raising operator in each such factor has degree one for $h_J$. For each weight $\gamma$ of $R$ put $u_J(\gamma)=\langle\gamma,h_J\rangle$, possibly a half-integer, and use multiplicities. Write
$$
 Z_{J,\ge c}(t)=\prod_{u_J(\gamma)\ge c}(1-t\Theta_\gamma).
$$
Replace the earlier $z_J,C_J$ by
$$
 z_J(t)=\frac{Z_{J,\ge0}(t)}{Z_{J,\ge1}(qt)},
 \qquad
 C_J(t)=\frac{z(t)}{z_J(t)}
 =\prod_{u_J(\gamma)<0}(1-t\Theta_\gamma)\,
   \prod_{u_J(\gamma)\ge1}(1-qt\Theta_\gamma).
 \tag{6}
$$
The first expression is a formal series, the second a polynomial. After passage to $H_J$ the first becomes a polynomial. Indeed in a string for the diagonal $\mathrm{SL}_2$ of the root factors in $J$, the scalar for geometric Frobenius decreases by $q^{-1}$ per increasing step since $\Theta_{a_i}=q^{-1}$ on that quotient. Use the centralizer of this diagonal action in the torus with $a_i$ all trivial for $i\in J$ to split into simultaneous character spaces before taking strings. Equivalently evaluate at each point of the reduced torus scheme of $A_J$. After the half-grading twist the torus element there centralizes those root factors. The quotient in (6) cancels all the nonnegative terms except each top one. Thus its value is exactly the inverse factor on the kernel of the **sum** of the raising operators. It is invariant under the remaining Weyl group. The same detection proof as in §5.1 gives the two assertions there using these new polynomials.

The subtraction in §5.2 only needs that whenever $J\subseteq K$ the image of $C_J$ divides that of $C_K$ **on $H_J$**. To check this, the product on the image of $C_J$ consists of every weight of each diagonal $J$-string except the highest. The grading for $K\setminus J$ is constant on such a string, as the components commute. Consider a nonterminal step and its successor. If the first has negative $K$-degree, its factor occurs in the first product for $C_K$. If its degree is nonnegative, the successor has $K$-degree at least one and contributes the desired factor to the second product, since its weight scalar is $q^{-1}$ times the first one. These choices never use a factor twice. The statement holds in $A_J$ itself, since all string steps with the same $J$-degree and centralizer character give identical Laurent monomials there. Alternatively divide the two polynomials as formal series at zero and use the pointwise degree bound on every component of the reduced ring. Thus the quotient lifting and simultaneous splitting proof gives (5) again.

At the lifting step for $J$ multiply the lift on the left by a polynomial $g_J$ in the $\Theta_{a_i}$ for $i\in J$ which equals one when these variables equal $q^{-1}$, and vanishes to sufficiently high order at all other joint eigenvalues on the geometric standard space. This does not change its prescribed image in $H_J$ or any required vanishing on the other quotients. One may take a product of single-variable interpolation polynomials. On each connected component of the fixed Springer fiber, a line operator is its scalar plus a nilpotent. This follows for example from the positive cohomological degrees of the nonconstant part of its Chern character. Choose powers greater than the dimension of the flag variety. This ensures vanishing also on the groups of all closed supports used below.

## 2. A virtual quotient becomes an actual bundle

For the term indexed by $J$ in (5) it suffices to work on the support $Y^J$ of §5.3 and its open and closed components where every $\Theta_{a_i}$ for $i\in J$ has scalar $q^{-1}$. This follows from the support proof there and the just specified projections. On these components define $\mathcal U,\mathcal V$ to be the homogeneous subbundles of the constant $W$ bundle associated to the parts of $R$ of $h_J$-degree at least zero, respectively at least one. Both reference subspaces are Borel stable. The positive Levi roots cannot decrease this degree, and the off-Levi radical kills $R$. On this support $N$ maps $\mathcal U$ into $\mathcal V$, because on $R$ its only potentially nonzero components are simple raising operators in $J$.

Use the eigenvalue $\lambda$ of $\rho(s^{-1})$ to form the ambient constant spaces $W_\lambda$ and the corresponding eigenbundles. Set
$$
 U=\mathcal U_\lambda,\quad V=\mathcal V_{\lambda/q},
 \qquad E=W_\lambda,\quad F=W_{\lambda/q}.
$$
We have a commutative diagram of inclusions and maps $d\rho(N):E\to F$, $U\to V$. In the ring of vector bundles the contribution of the eigenvalue $\lambda$ to $z_J(t)$ is precisely
$$
 \Lambda_{-\lambda t}(U^\vee)/\Lambda_{-\lambda t}(V^\vee).
$$
Here the exterior classes have no scalar attached other than the indicated argument. This follows from the Borel weight filtration, including the $q$ multiplying $t$ in the denominator of (6). The diagonal string count in §1 shows $\operatorname{rank}U\ge\operatorname{rank}V$ even where some simple component of $N$ vanishes. Indeed it depends on the prescribed scalar values of $s$ on the simple root lines, not on the ranks of those components.

By temperedness, $E\to F$ is surjective when $|\lambda|\le1$, and injective when $|\lambda|>1$. To see this, decompose the ambient parameter into bounded Weil representations tensored with symmetric powers of $\mathrm{SL}_2$. The operator is the ordinary raising operator, an isomorphism between successive individual steps. A missing predecessor can occur only at the bottom, whose eigenvalue has modulus at least one. A missing successor can occur only at the top, of modulus at most one. These facts give the stated implications, including the half-integral middle steps.

If $|\lambda|>1$, injectivity and the rank inequality make $U\to V$ an isomorphism and the contribution is one. If $|\lambda|\le1$, the induced map of quotients
$$
 E/U\longrightarrow F/V
$$
is surjective, because the ambient map is. Its kernel $Q_\lambda$ is an actual bundle. Comparing the two short exact sequences with the ambient kernel gives
$$
 \frac{(1-\lambda t)^{\dim\ker(E\to F)}}
 {\Lambda_{-\lambda t}(U^\vee)/\Lambda_{-\lambda t}(V^\vee)}
    =\Lambda_{-\lambda t}(Q_\lambda^\vee).
$$
All expressions are identities of series with constant term one. The right side is a polynomial. Multiplying over eigenvalues proves that $D(t)/z_J(t)$ acts polynomially on the indicated closed support. Using (5) and the projection formula as before proves (3), without a direct-sum restriction across the active rank-one factors.

## 3. What this leaves open

The quotient-bundle computation does not require rank-one components as such. It works whenever the detected piece has a compatible half-grading with $N\mathcal U\subset\mathcal V$ and the corresponding rank inequality. It is the earlier Hecke ideal decomposition which depends on commuting isolated components. For a connected root system of higher rank the coordinates $\Theta_{a_i}-q^{-1}$ and the finite simple generators do not have the independent projection description from §5.2. This proof gives no general decomposition in that case.
