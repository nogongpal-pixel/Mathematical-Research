# Widths five and six

The Lean module `SmallSix.lean` proves `DK72.unimodal_five`,
`DK72.unimodal_six` and `DK72.either_six`. Its proof differs from the
quasipolynomial interpolation in the first draft. It also identifies
possible peak locations, even when the maximum is attained more than once.

Write $F_{m,n}(t)$ for the coefficient of degree $t$, extended by zero
at negative indices. Define $D_{m,n}(t)=F_{m,n}(t)-F_{m,n}(t-1)$,
$U_m(t)=F_{m,\max(t,0)}(t)$ and $C_m(t)=\sum_{j=0}^t U_m(j)$.
Since no part can exceed the weight, $U_m(t)=F_{m,n}(t)$ for $n\ge t$.
Symmetry and the rectangle recurrence give

$$
U_m(t)=U_{m-1}(t)+U_m(t-m)+U_{m-1}(t-m).
$$

For $n\ge1$, $m\in\{5,6\}$ and $t\le 3(n+1)+1$, the exact difference is

$$
D_{m,n}(t)=U_m(t)-U_m(t-1)-2U_{m-1}(t-n-1)
 +2C_{m-2}(t-2n-2)-2H(t-3n-3),
$$

where $H(0)=1$, $H(1)=3$ and all other values vanish. The proof
(`d0`–`d3`) successively expands the shifted difference recurrence

$$
D_{m,n+1}(t)-D_{m,n}(t)
 =D_{m-1,n+1}(t-n-1)+D_{m-1,n}(t-n-1).
$$

It uses $C_j(t)-C_j(t-2)=U_j(t)+U_j(t-1)$ and
$C_j(t)=H(t)$ for $j=2,3$ and $t\le1$.

Set $p_4(n)=2n+1$, $p_5(n)=\lfloor(5n+3)/2\rfloor$,
$p_6(n)=3n+1$ for $n\ge1$. The `band5` and `band6` lemmas check the sign
for $p_m(n)-2\le t\le p_m(n)+3$. The functions `W` and `Y` give exact
formulas for $8100U_m$ and $8100C_m$ using polynomial parts and residue
terms of periods 3 and 5. Both formulas are proved by recurrence
(`closedU`, `closedC`). For $1\le n<16$ the strip is checked by direct
kernel reduction of the formulas. For $n\ge16$, the error relative to the
polynomial part of $8100D$ has absolute value at most 70000 for width
five and $70000+2400n$ for width six. Substitution of $n=16+2x$ and
$n=17+2x$ for width five, or $n=16+x$ for width six, gives the sign
after these errors by comparing polynomial coefficients on $x\ge0$.

The difference recurrence propagates these signs outside the strip.
Let $p=p_m$ and $l=p_{m-1}$. On the left, $t<p(n)-2$ implies
$t\le p(n-1)$ and $t-n\le l(n-1)$ for $n>1$, since both peaks
increase by at most three and $p(n)\le n+l(n-1)+3$. The increment
from $n-1$ is nonnegative by the lower width. On the far right,
$t>n+l(n)$ makes both parts of that increment nonpositive, so
induction from $n=1$ gives $D_{m,n}(t)\le0$. In the last remaining
region, $p(n)+3<t\le n+l(n)$, the increment to $n+1$ is nonnegative,
and $t>p(n+1)$. Increasing $n$ until the strip is reached preserves
the desired upper bound. This is the content of `Profile.left`,
`Profile.far` and `Profile.right`.
