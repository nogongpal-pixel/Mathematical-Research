# Source check for Dousse–Kim 7.2

This document records a second AI review of the mathematical steps that changed between the draft and paper/DK72.tex. It is not human peer review. The independent arithmetic programs described below are separate from the kernel replay in Lean/logs.

The reviewed LaTeX source had SHA-256 `fa8ab109075efada4c699572e7e0181927d560ea489c89630ffe752e843854d4`. The first credited edition had SHA-256 `ebaee1fe3cd9ba24fc057e3b41c5c021c98053984a423892ded2536322ec6e71`. The author line, PDF metadata and AI disclosure changed. The body from `\begin{document}` onward was byte-for-byte identical in those two editions.

The current edition adds links to the formal statements and verification logs, clarifies the cases in Section 5 and updates the bibliography. The text from `\begin{abstract}` through the end of Section 4 matches the first named edition byte for byte.

## Source and Lean statements

Conjecture 7.2 on p. 18 asks for weak unimodality at $t=1$. The exchange of dimensions follows from symmetry on p. 2 and is now explicit. In Origin.lean the two Gaussian factors multiply to
\[
\frac{(q)_{m+n-k}}{(q)_k(q)_{m-k}(q)_{n-k}},
\]
as in (2.2), with the correct staircase shift and upper limit. The theorem original_coeff identifies this polynomial's coefficients with the recurrence (2.3). Both entry points in Main.lean quantify over all natural dimensions, including the constant polynomial for a zero side. The extended sequence has a positive term at $mn$ followed by zero, so a weak peak cannot occur past $mn$. The bound on the constant part for the quasipolynomial argument covers $k=0$ separately.

## Raising operators

Distinct edges either have disjoint supports or share a source or destination, in which case both orders vanish. The same-edge commutator telescopes by $w_i-w_{i-1}=N+1-2i$. At degree $d$ let $r=k(N+1)-2d>0$. If $UDv=-av$ with $a>0$ and $v\ne0$, then $Dv\ne0$ and the commutator on the next lower degree gives $UD(Dv)=-(a+r+2)Dv$. Starting at $a=r$ would force nonzero vectors below the minimum degree. Thus injection holds below the center, and reflection proves the other half. This supplies the Gaussian unimodality result in Lemma 2.

## Near arc

The two ranges give $(m+n)\theta\le6.16$ and $\le6$, respectively, with $m\theta\le3$. The normalized sine ratios are positive and at most one. The product estimate applies to the actual numerator ratios and cosine, even when a cubic lower bound is negative. The square-sum bound reduces to $n^2\ge9n+1$ and the cosine loss to $n^2\ge6m$. Both hold for $100\le n$ and $m\le n$. The losses add to $mn^2\theta^2/8$. The smaller integration interval lies inside the near arc and the integral with factor $49/50$ is $4165/1536>5/2$.

## Discrete tail

The normalized recurrence starts at $1,1/2,1/4$. Summing $mc_i=8(i+1)c_{i+1}+ic_i$ gives the stated partial-sum estimate. The induction closes by $9\lfloor s/3\rfloor\le3s$. For $3s\le m$ use $0.7^2<0.79^3$. Otherwise $s-1\ge0.3m$ and $u_s/u_{s-1}\le1$. The bounds $(9/8)0.79=711/800<0.89$ and $7(m+1)\le8m$ give the claimed bound on $V$. Exact rational comparison confirms $(301/300)^{11}(89/100)^2<1$, $(89/100)^{10}<1/3$, and
\[
64\cdot300^{11}/3^{60}
=640000000000000000000000/239299329230617529590083<4.
\]
The argument works already at $m=300$, consistent with the overlapping formal bounds.

## Independent finite arithmetic

The Python programs dk_small.py and dk_tail.py implement the finite calculations in the paper. The additional C++ program obtains all coefficients by exact polynomial division at fixed height, without the packed representation. It compares total masses with the binomial expression for the Delannoy number and checks the central values and the finite-difference tables. The file box_check.txt reports 84,269 central comparisons and 1,548 additional extrapolation tests. These counts describe the arithmetic audit, not the steps of the Lean proof for widths through six.

The program independent_tail.py obtains the residual coefficients by multiplying the Delannoy generating function by the exponential with parameter −2n. The rational comparison uses one common denominator. All 294 inequalities are strict. The maximum of the scaled square at m = 7 is less than 3.544. See tail_check.txt for the rational value.

The two independent programs were rerun from the material in this folder. Their outputs matched the two reports byte for byte.
