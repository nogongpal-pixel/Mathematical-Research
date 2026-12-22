# Direct finite-weight calculation for the A3 symbol alphabet

Run from this directory with Python 3.9 or newer, standard library only.

```sh
python3 check_symbols.py 7
```

[results7.txt](results7.txt) records the output through weight seven.
Omitting the optional weight limit runs a quicker check through weight six,
recorded in [results.txt](results.txt). The cost grows rapidly. This calculation uses
exact integer and rational arithmetic throughout. It checks finitely many
weights and does not prove the formula at arbitrary weight.

The alphabet is [He, Li and Yang, arXiv:2103.02796](https://arxiv.org/abs/2103.02796),
equation (2.7). Take the first entries to be $u,v,w$ as on page 16.
There are no additional adjacency exclusions from equation (2.19).

## How the rank calculation works

For the nine polynomials $L_i$ in the given order, put $D=\prod_i L_i$.
The column indexed by $(i,j)$ of $W$ is the list of polynomial coefficients
of
$$
D\,d\log L_i\wedge d\log L_j
=\left(\prod_{h\ne i,j}L_h\right)dL_i\wedge dL_j
\quad(i\ne j).
$$
Diagonal columns vanish. Each row records one monomial and one pair of
coordinate differentials. Multiplication by $D$ is injective over the
rational function field. Therefore comparing polynomial coefficients
imposes the full rational-function identity. The script computes a row
basis of $W$ by exact elimination.

Write $V=\mathbb Q^9$ and $S_0=\mathbb Q$. Use the matrix $A_k$ of the
inclusion $S_k\hookrightarrow S_{k-1}\otimes V$, with $S_1$ spanned
by the three physical letters. Any admissible weight-$(k+1)$ tensor
belongs to $S_k\otimes V$ because fixing the final letter leaves all
earlier conditions in force. Inside this space only the last wedge
remains to be imposed. Its matrix is
$$
M_{(p,r),(a,j)}=\sum_i (A_k)_{(p,i),a}\,W_{r,(i,j)}.
$$
Here $p$ indexes a basis of $S_{k-1}$, $a$ indexes a basis of $S_k$,
and $r$ indexes a row of the reduced $W$. The prefix inclusion is
injective, so requiring zero in these prefix coordinates is equivalent
to requiring zero for every original prefix word.

The table gives the number of variables, rank and nullity of each
successive system. At weight one the rank counts the excluded first
letters. At every higher weight the dimension is the number of columns
of $M$ minus the number of its pivots. Row operations preserve the
rational span, including divisions by the common divisor of an integer
row. At intermediate weights the script constructs $A_{k+1}$ by back
substitution and clears denominators separately in each column. It
verifies $M A_{k+1}=0$ and a nonsingular diagonal block on the free
coordinates. At the last weight only the rank is needed. The script permutes the
active columns at this step to reduce fill-in during elimination. Zero
columns are still included when computing the nullity.

The dimension formula is used solely in a final assertion, after all
ranks have been calculated. There is no sampling of kinematic points,
reduction modulo primes, or dependence on a Hilbert-series argument.
