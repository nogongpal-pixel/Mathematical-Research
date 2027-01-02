# A classical-group discrete pairing with repeated exponents

**Model ID:** GPT-6 (exact ID unavailable)

This note gives a case of the discrete pairing (D) in the fixed ambient test reduction of the article. It includes nontoral supercuspidal support of unbounded corank. It treats split symplectic and split odd special orthogonal groups with a grading torus, and their products with general linear groups. The argument proves complete reducibility of the actual Jacquet module before using matrix coefficients. The Jacquet formulas and the parameter identifications cited below are external mathematical inputs. There is no Lean verification of them here.

## 1. Statement

Let $F/\mathbb Q_p$ be finite and let $G_n$ be split $\mathrm{Sp}_{2n}$ or split $\mathrm{SO}_{2n+1}$. Take $G=G_n\times\mathbb G_m$ with grading $\nu$ the second projection. Use the positive standard parabolic and anti-dominant exposing character convention of §5 of the article. The argument also works with further split torus and general linear factors, using a degree-one grading on the whole group. Write $W$ for an arbitrary algebraic representation of the dual group with a commuting bounded Weil action, satisfying the grading condition. The test can couple the factors in any way.

Write $\pi=\pi(\phi,\eta)$ for a discrete series of $G_n(F)$ in the Arthur parametrization and use Atobe's Whittaker convention. Write $S_j=\operatorname{Sym}^{j-1}(\mathbb C^2)$ for $j\ge1$. In the standard representation of the dual group the parameter is a multiplicity-free sum
$$
 \phi=\bigoplus_\delta\bigoplus_{x\in X_\delta}\delta\boxtimes S_{2x+1}.
$$
Here $\delta$ is an irreducible bounded self-dual Weil representation, identified with a unitary supercuspidal of $\mathrm{GL}_{d_\delta}(F)$ by local Langlands. Each $X_\delta$ is either integral or strictly half-integral, with $x\ge0$, by the parity of the self-dual form. Denote the sign on a summand by $\eta_\delta(x)$ in the enhanced component group convention. Impose the condition

* For each $\delta$ the signs on the list of $X_\delta$ in increasing order alternate. The single transition from the smallest entry to the second smallest may have equal signs **when the smallest entry is zero**. **(C)**

There is no bound on the gaps or the number of entries. The ordinary alternating case includes strongly positive discrete series. The exception allows a collision at a zero exponent. The proof will deal with an actual repeated summand in the smaller tempered parameter.

**Theorem.** Use the Arthur and general linear parameters for the tests, their usual product convention, and the shell and factor properties (S). Tensor $\pi$ with any smooth unitary character of the grading torus, and denote the product by $\sigma$. For every integral anti-dominant $b$ nonnegative on the weights of $W$, let $P=MU$ have as its Levi the zero simple coroot pairings of $b$. Put $R=(W|_{\widehat M})_{b=0}$ and $d=v_F\circ\nu$. Under (C), every smooth coefficient $c$ of the actual normalized module $r_P\sigma$ and every $p\in\mathcal S_R(M)$ satisfy
$$
 D_\sigma(t)\sum_jt^j\int_{d(m)=j}p(m)c(m)\,dm\in\mathbb C[t,t^{-1}],
 \qquad D_\sigma(t)=L(0,\sigma\nu_t,W)^{-1},\quad \nu_t=t^d. \tag{1}
$$
Take compact tests if $R=0$. Indeed the stronger comparison (J) holds for this discrete datum at every unitary twist. The theorem is valid simultaneously for all standard Levis on which the classical discrete factor satisfies (C) and the other discrete factors have the usual general linear segment parameters.

By the fixed ambient test and induction reduction, under (S), (A), (Q) and transport compatibility, multiplication by any locally constant function on the monoid preserves (S2) for every ambient family induced from these data. This conclusion uses the actual full spectral space on the input side. It does not require a locality theorem for other discrete factors. Section 8 below extends the theorem further to the alternative (C′) on any number of lines.

## 2. Inputs from Atobe and Zelevinsky

We use the following precise parts of H. Atobe, [*Jacquet modules and local Langlands correspondence*, arXiv:1812.06607v1](https://arxiv.org/pdf/1812.06607v1), pp. 3–6, 8–10, 12–13. The published article is [Invent. Math. 219 (2020), DOI 10.1007/s00222-019-00918-w](https://doi.org/10.1007/s00222-019-00918-w). Numbering below refers to the arXiv text.

* Sections 2.1–2.2, Theorem 2.1, Lemma 2.2 and Proposition 2.3 give the general linear segment conventions. For a fixed unitary supercuspidal $\delta$ put $\delta_x=\delta|\det|^x$. Write $[x,y]_\delta$ for the unique simple subrepresentation of $\delta_x\times\delta_{x-1}\times\cdots\times\delta_y$ when $x-y\in\mathbb Z_{\ge0}$. It is a twist of a discrete series. Every general linear irreducible with support on this line is the unique simple subrepresentation of an induction of such segments ordered by nondecreasing starts, with nondecreasing ends in a tie. For distinct unitary cuspidal lines the resulting irreducibles induce irreducibly. In particular after fully refining the GL block, the concatenation of the descending strings in this order occurs as a cuspidal word. This also follows by embedding into the induction of the letters and using Frobenius reciprocity.
* Atobe §3.1, Theorem 3.1 and §3.3 give the discrete and tempered parametrizations. In particular a sign assignment on repeated copies must agree on identical summands, and must satisfy the component group central condition. Otherwise the designated packet member is zero. Removing a pair of identical summands from a tempered parameter corresponds to realizing the original member in unitary tempered induction with precisely that parameter, by Theorem 3.1(4).
* Atobe §2.2 defines $\operatorname{Jac}_{\delta_x}$ by selecting the terms with first factor $\delta_x$ in the **semisimplification** of the normalized maximal Jacquet module of type $\mathrm{GL}_{d_\delta}\times G_{n-d_\delta}$, retaining multiplicities of the residual representations. Lemma 4.1 and Theorem 4.2(2),(4) are the rules used below. They apply to good-parity tempered parameters, including the repeated zero blocks. We do not assume a splitting from these rules.
* The underlying results on discrete parameters use Mœglin and Xu, as described by Atobe. For the strictly alternating case there is also a direct ladder reference, H. Atobe, [*An analogue of ladder representations for classical groups*, arXiv:2209.15163v1](https://arxiv.org/pdf/2209.15163v1), Definition 3.1, Remark 3.2, Theorem 3.8 and Corollary 3.10. In particular that corollary proves complete reducibility for ladder Jacquet modules. We give a separate argument below to include the exceptional transition in (C).
* We also use exactness and transitivity of normalized Jacquet functors, finite length and the Bernstein center theorem that separates distinct supercuspidal support points up to conjugacy. For the general linear local factors we use the usual parameter of a shifted segment. All parameter statements concern the specified correspondence.

## 3. Fine Jacquet words

Call the exponent $x$ of a summand its height. At a good-parity tempered state, a nonzero step labelled $\delta_x$ requires that this summand be present and $x\ge0$. For a positive height of multiplicity one the rule replaces $x$ by $x-1$ with its sign, deleting the summand if $x=1/2$. Deletion is permitted only if the remaining enhancement is valid. If the new height already exists, the signs must coincide. For a zero height of multiplicity one the step vanishes. For zero of multiplicity two the step removes both zero summands and restricts the enhancement. Each nonzero result of these rules is a single irreducible tempered member with multiplicity one.

Starting from (C) these are all the rules that can occur, as follows independently on every $\delta$-line. Lowering an entry cannot pass an entry below it. At a positive collision the two entries were adjacent in the ordered list and their signs are opposite, so the step is zero. A deletion at height $1/2$ removes the lowest entry and the remaining signs still alternate. In the integral case the only possible collision is with the original zero summand, by the exceptional sign agreement in (C). Once that collision occurs, no third copy can arrive while the pair remains, because the sign of the next entry is opposite. A zero step deletes this bottom pair, leaving an alternating list. In particular there is at most one zero step per line over the entire word.

Thus every fixed ordered word of supercuspidal letters extracted from consecutive GL blocks, with the classical factor left at the end, has residual semisimplification either zero or a **single irreducible with multiplicity one**. This is an assertion about one ordered word, including words in which the same letter recurs. By exactness, iterating the semisimplified rules gives precisely its multiplicity in the fully refined Jacquet module. We need no assumption on extensions in intermediate modules.

## 4. From the words to the actual module

Fix a standard parabolic with Levi
$$
 \mathrm{GL}_{n_1}\times\cdots\times\mathrm{GL}_{n_s}\times G_{n_0},
$$
suppressing the grading factor. For each simple constituent $I$ of the actual Jacquet module, record the **multiset** of supercuspidals of each GL block, in order of the blocks. These are points of the Bernstein variety for the product of GL factors. Choose the ordered segment presentation of §2 within each block, grouping the finitely many distinct lines in a fixed order. Each copy of $I$ contributes at least one copy of its residual classical factor together with the resulting fully refined word in the fine Jacquet module. Indeed the general linear embeddings into the inductions of the letters give this occurrence by Frobenius reciprocity. Transitivity and exactness preserve the lower bound when summing over a composition series of the coarse module. In particular it follows the rules of §3.

We show that the multisets determine this ordered segment presentation uniquely. Fix one line and one GL block. Retain labels on the original summands while their heights decrease. Let $n_x$ be the number present at height $x$ before the block and $a_x$ the number of occurrences of the letter $\delta_x$ in this block. At the end of the block the positive occupancies are
$$
 n'_x=n_x-a_x+a_{x+1}.
$$
For integral heights the analogous formula at zero is $n'_0=n_0+a_1-2a_0$. On a half-integral line $a_{1/2}$ is the number deleted. All positive heights are distinct. As entries cannot pass and deletion occurs only at the bottom, the starting and ending lists identify which original entries moved and how many positive steps were taken on each. More explicitly, with both lists ordered from largest to smallest the surviving labels are an initial part of the old list, matched in order. If the two bottom labels finish at zero they can be listed in their original order. In the integral case $a_0$ counts the pairs removed. Their positive steps, if any, end with the move from one to zero. In the half-integral case a deleted label contributes its descending steps through $1/2$.

For clarity, the segment boundaries are forced as well.

1. In any single segment, consecutive positive letters $x,x-1$ lower the same original summand, since after the first move there is exactly one summand at the second positive height. A segment ending in zero either consists of zero alone or ends in $1,0$. In the latter case the move from one created the pair just removed.
2. All positive steps on a given label within this block form one descending segment, possibly followed by its zero step. Indeed they cannot be split between two segments, since the later segment on the same label would start at a strictly smaller height than the earlier one. This contradicts the nondecreasing start convention.
3. If a pair present at the start is removed in this block, the zero step occurs as a singleton. No move from one can enter that pair before deletion. If a pair is created and removed in this same block, zero must be appended to the segment ending at one, since starting a new segment at zero after a positive start is forbidden.

Thus all segments are determined, and the tie convention fixes the ordering. This argument applies successively to each block, using the resulting configuration from the preceding one. The residual classical representation is then determined by the unique fine word rule. Consequently at most one isomorphism class of $I$ occurs with those multisets. Its multiplicity is at most one, since each copy contributes the canonical word at least once and the entire multiplicity of this word is one by §3.

A repeated letter within a block is compatible with this count. A repeated identical segment would contradict it. The initial positive heights on the line are distinct and at most one segment can start at zero. Alternatively, Atobe Lemma 2.4 gives a factorial contribution to the canonical word multiplicity from each repeated identical segment.

Distinct lists of GL multisets, including the precise twists, are separated by the Bernstein center of the GL product, acting naturally on the module and commuting with the classical factor. On a finite length module choose a central element separating the finitely many points and use the primary projectors with powers bounded by the length. Each nonzero summand has length one by the preceding count. This proves **complete reducibility of the actual Jacquet module in the case at hand**. In particular semisimplified formulas have not been substituted for a coefficient identity.

## 5. The nilpotent comparison for all faces

Each simple module $I$ of §4 embeds on its GL factors in the segment inductions just obtained. Its residual representation is tempered. A remaining double zero on a line can be replaced by induction of the unitary general linear supercuspidal $\delta$ against the smaller parameter with this pair removed, by Atobe Theorem 3.1(4). Iterating gives an inducing test $E_I$ from a unitary discrete datum with unramified shifts, in which $I$ is a subquotient. Its local parameter, viewed in the dual Levi $\widehat M$, is the sum of the shifted GL segments, the residual tempered parameter and the contragredients of those segments in reverse block order. The residual double zeros in this description have the same parameter as that induction. No local factor of a non-tempered irreducible GL quotient is being substituted for the factor of its inducing test.

We compare this parameter with $\phi$ **inside the dual classical group**. Denote by $(r,N)$ the Weil–Deligne form of $\phi$, using geometric Frobenius of norm $q^{-1}$. In the standard self-dual space a summand $\delta\boxtimes S_{2x+1}$ is a string of Weil spaces
$$
 \delta_x,\delta_{x-1},\ldots,\delta_{-x},
$$
and $N$ raises the exponent by one. Here on the Weil side $\delta_z$ means $\delta|\cdot|^z$. The invariant form pairs exponents $y$ and $-y$ nondegenerately. For each GL block take the positive positions extracted from each original string as prescribed by §4. They form consecutive pieces, one per segment in the block. Put the opposite negative positions in the dual GL block. The middle positions of a surviving string form the residual parameter. This construction so far covers every step except removal of a double zero.

Here are the details for that removal. There are two zero spaces, one from the shortened longer string and one from the original height-zero summand on the same line. They form the tensor product of $\delta$ with a nondegenerate symmetric multiplicity plane over $\mathbb C$. Indeed for integral heights the $\mathrm{SL}_2$-strings have symmetric form, and the two orthogonal zero directions have nonzero norms in that plane. Replace these directions by two paired isotropic lines. Each has nonzero projection onto the original longer-string direction. Assign one line tensored with $\delta$ to the GL block taking the zero step, and the other to its dual block. The map from exponent $-1$ to the original middle has nonzero projection onto both lines, and both lines map nontrivially to exponent $1$. If the steps $1,0$ occur in the same block, the arrow from the chosen zero line to $1$ is retained in its segment, as required by §4, with the corresponding dual arrow retained on the other side. If the steps occur in different blocks these two arrows also cross block boundaries. The other two arrows always cross. All these crossing arrows go towards an earlier block in the order displayed below. If the double zero is **not** removed, both spaces remain in the residual classical summand and no isotropic choice is necessary.

Thus we have an orthogonal or symplectic decomposition in standard Levi order
$$
 E_1,\ldots,E_s,\quad E_{\mathrm{res}},\quad E_s^\vee,\ldots,E_1^\vee.
$$
Here “decomposition” uses the pairing between opposite blocks and the nondegenerate restriction on the middle. The full Weil action is unchanged. Let $N_0$ be the block-diagonal part of $N$ in this decomposition. It preserves the form infinitesimally, because the original relation between dual blocks is preserved on projection. Every arrow remaining on the GL side is a nonzero scalar times the standard arrow between adjacent copies of the same Weil representation after accounting for the twists. Rescale along each segment and contragrediently on its dual. On a residual centered string the retained arrows likewise give the ordinary centered parameter with invariant form. Indeed one may intertwine a chain with nonzero consecutive scalars by diagonal rescaling, and on an irreducible self-dual string the invariant form is unique up to scalar. A scalar rescaling corrects this form. Repeated zero spaces with no arrows use the ordinary nondegenerate multiplicity form. Hence $(r,N_0)$ is exactly the parameter of $E_I$ in the dual Levi up to conjugacy. All identifications may be taken in the indicated classical group. In odd orthogonal dimension an orthogonal conjugator of determinant $-1$ is corrected by the central scalar $-1$. The symplectic isometries already belong to the symplectic group.

On these standard blocks the exponents of the central cocharacter $b^\vee$ have order
$$
 b_1<\cdots<b_s<0<-b_s<\cdots<-b_1,
$$
with the zero entry used on the residual classical space when present. This follows from anti-dominance and the requirement that $M$ is the full zero Levi. The extra grading torus acts centrally and has no effect on the adjoint degrees. Positive positions on each string were taken from the top down in order of GL blocks. Therefore every component of $N-N_0$ has strictly negative $b$-degree, including the middle arrows just described. In particular this is a statement in the dual Lie algebra for the chosen cocharacter, independent of the algebraic representation $W$ to which the local factor is applied.

Write $dW$ for the differentiated action. Since $W$ has no negative $b$-degrees,
$$
 dW(N-N_0)|_R=0,\qquad
 \ker(dW(N_0)|_R)\subseteq\ker dW(N).
$$
Both spaces carry the same Weil action on the inclusion, also in the presence of the commuting Weil action on $W$. Taking inertia invariants and Frobenius determinants proves
$$
 D(E_I,R;t)\mid D_\sigma(t).
$$
The degree-one grading makes the twist variable $t$ the same in both determinants. A smooth coefficient of a subquotient lifts by extending a functional and averaging over a fixing compact open subgroup. The shell form of (S2) at the shifted inducing data of $E_I$ and §4 now prove (1). For direct products with GL factors use the ordinary discrete segment Jacquet rule on each extra factor. There too the crossing arrows have negative degree. The sum of these Lie algebra elements has the same property for any coupled $W$.

## 6. Examples with nontoral support

Take the unramified quadratic extension $E/F$. Choose a character of the cyclic group $\mathbb F_{q^2}^\times/\mathbb F_q^\times$ of order $q+1$, inflate to the units of $E$, and set its value on the common uniformizer to one. Let $\delta$ be the induction of the associated Weil character from $W_E$ to $W_F$. The conjugate character is its inverse and distinct, so $\delta$ is irreducible, bounded and two dimensional. It is orthogonal. In a basis for the two $W_E$ characters a Frobenius lift interchanges their lines with square one. Indeed the transfer to the index-two Weil subgroup of a Frobenius lift is represented by its square, and the character is trivial on $F^\times$ viewed inside $E^\times$. The cross-pairing is a symmetric invariant form. In particular $\delta$ corresponds to a genuine $\mathrm{GL}_2$ supercuspidal and has determinant of order two.

1. For $G_n=\mathrm{SO}_{4k+1}$ take $\phi=\delta\boxtimes S_{2k}$ and the trivial sign. It is symplectic and discrete. The steps $k-1/2,k-3/2,\ldots,1/2$ reach the trivial classical group. The support Levi has $k$ copies of $\mathrm{GL}_2$, hence split-center corank $k$ even with the grading torus. This gives arbitrary $k\ge2$.
2. For $G_n=\mathrm{Sp}_{4m+4}$ use
$$
 \phi=\delta\boxtimes(S_{2m+1}\oplus S_1)\oplus\mathbf1\boxtimes S_1,\qquad m\ge1,
$$
with all signs positive. Its dimension is $4m+5$ and determinant one. This is the exceptional transition of (C). The steps $m,m-1,\ldots,1$ on the $\delta$-line leave a repeated zero, followed by the step $0$ leaving only the trivial parameter in the one-dimensional dual standard space. The support contains $m+1$ copies of $\mathrm{GL}_2$. On a face whose GL block takes the whole string through zero, the isotropic change of basis in §5 is essential.
3. Repetition among the positive letters is possible even in the alternating case. For $G_n=\mathrm{SO}_{27}$ take $\delta\boxtimes(S_8\oplus S_4)$ with signs $-,+$ respectively and $\mathbf1\boxtimes S_2$ with sign $-$. The total sign is positive. The word on the $\delta$-line
$$
 (3/2,1/2,\ 7/2,5/2,3/2)
$$
is nonzero by §3. The exponent $3/2$ occurs twice. The proof of §4 uses multiplicity one of the whole ordered word, with no distinct-letter requirement.

In the first two cases the stated terminal supercuspidal word occurs in the Jacquet module, hence identifies the support by supercuspidal support theory. Equivalently each selected cuspidal tensor is isolated up to its isomorphism class on the corresponding support summand at the terminal Levi and furnishes a quotient, so Frobenius reciprocity applies.

## 7. Where the alternating-sign proof stops

Adjacent equal signs at a **positive** lower height can cause a repeated positive summand after shortening. Atobe Theorem 4.2(3) then involves an induced representation and a difference of packet terms. The single-word count of §3 is no longer a consequence of the rule, and the sign and degree analysis for the deleted arrows requires further work. The next section treats a particular positive collision. No failure is inferred in the other cases. The argument does not treat even special orthogonal groups or arbitrary reductive groups.

## 8. Additional case with a repeated positive summand

One positive collision can be handled without a general analysis of Theorem 4.2(3). Enlarge (C) by allowing any number of additional, distinct self-dual lines $\delta$ each having exactly
$$
 X_\delta=\{x,1/2\},\qquad
 x\in 3/2+\mathbb Z_{\ge0},\qquad \eta_\delta(x)=\eta_\delta(1/2)=-1. \tag{C'}
$$
On each line use either the rule in §1 or this alternative. **The conclusions of §1 still hold.** For $x=3/2$ and $\delta=\mathbf1$ see also Atobe, [arXiv:2209.15163v1](https://arxiv.org/pdf/2209.15163v1), Example 3.11, which treats the nonladder example on $\mathrm{SO}_7$. We give the argument for the stated multivariate case, including interactions between the different lines. In particular it does not assume complete reducibility of arbitrary Jacquet modules of tempered residual representations.

### 8.1. The possible words

For letters on distinct unitary cuspidal lines, adjacent interchange in a fully refined word preserves the residual class with multiplicities. To see this combine the two GL slots temporarily. A constituent contributing the given pair must have those two supercuspidals as its GL support. Its GL part is their irreducible product, by the unlinked criterion and uniqueness of supercuspidal support. The geometric lemma gives the two orders, each once in the appropriate refinement. This proves the interchange even when the dimensions of the slots differ. Compare Atobe, arXiv:1812.06607v1, proof of Lemma 2.6.

On a line as in (C'), put that line first. While the top is above $1/2$, the bottom cannot be deleted, since its sign is negative and deletion would violate the central condition. The higher entry can descend until it too reaches $1/2$. The parameter then contains two copies of $\delta\boxtimes S_2$ with equal negative signs. Let $T$ be the tempered representation associated with removing this pair and retaining the other data. Write $T^+$ for the member obtained by adding one copy with positive sign to those data. Denote $\delta_{\pm 1/2}$ by $\delta_\pm$. Atobe Theorem 4.2(3) at $1/2$ gives for the next step the following **Grothendieck class**
$$
 J=[\delta_+\rtimes T]-[T^+].
$$
Indeed the term with a retained single negative sign vanishes by the central condition. There is no summand on this line in the parameter of $T$. Atobe Lemma 4.1 and Theorem 4.2(2) give $\operatorname{Jac}_{\delta_+}T^+=T$, with all other letters on this line zero. On $\delta_+\rtimes T$ the corresponding cuspidal-letter derivatives are $T$ for each of $\delta_+$ and $\delta_-$, and zero otherwise, by the geometric lemma or Atobe Corollary 2.8. Hence the only nonzero subsequent derivative on this line is $\operatorname{Jac}_{\delta_-}J=[T]$. The entire allowed word on the line is therefore a prefix of
$$
    (x,x-1,\ldots,3/2,1/2,-1/2). \tag{2}
$$
For the other lines use §3, placing the line in question first. All completed words (2), and all prefixes stopping before $1/2$ is extracted, leave a single tempered class if applied to a good-parity tempered state with these data.

### 8.2. Why unfinished words have multiplicity one

Call a line unfinished if its prefix in (2) ends at $1/2$ after extraction of that letter. For any given ordered fine word, append the letter $-1/2$ on each unfinished line, in fixed order. By the interchange argument, the extended word can be evaluated by grouping the letters of each line. Its residual semisimplification is zero or a single irreducible tempered member, by §3 and §8.1. We prove that every simple constituent before appending contributes at least once to this extension.

First determine the original supercuspidal support on a line of (C'). One may perform the entire list (2), which leaves the nonzero tempered member without that line and no further possible derivative on it. For any simple representation of these classical groups, choose an embedding into supercuspidal induction and use normalized Frobenius reciprocity to obtain a full cuspidal word ending at a supercuspidal classical representation. If its support contains a GL letter on a given self-dual line, its first such letter may be moved to the front past all other lines by interchange. Thus the member just obtained has no further support on the line of (2). By transitivity and uniqueness of support, the original multiset on that line is exactly (2) up to permutation and taking contragredients individually, since the Weyl group of these groups acts on GL factors by permutations and contragredients. In the signed-coordinate root systems the classical tail is distinguished by the roots $\pm e_i$ or $\pm 2e_i$, whereas the roots of the GL factors have the form $\pm e_i\pm e_j$. This also distinguishes a nonempty rank-one tail from a GL block. More generally the same support accounting holds for every simple constituent after extracting any prefix, by the geometric lemma for supercuspidal induction.

It follows that a simple residual constituent after a word unfinished on this line has exactly one remaining GL supercuspidal on this line, of absolute exponent $1/2$. There must be a nonzero first derivative of that constituent at one of $\delta_\pm$ by the preceding embedding and interchange argument. Only $\delta_-$ is possible. Indeed, after moving this line to the front, §8.1 gives zero for a continuation by $\delta_+$. Exactness of Jacquet modules gives nonnegative multiplicities for all actual constituents, so none can contribute the forbidden letter. Repeat the argument successively on each unfinished line, using the same support accounting and vanishing for the resulting enlarged prefix. Each simple constituent therefore contributes to the appended word. The multiplicity bound of one for that word bounds the entire previous residual length by one as well.

To apply the occupancy argument of §4 on a (C) line, move that entire line to the front of the fine word, keeping markers for which letters came from each original block. This is an operation on the refined multiplicities alone. It allows the use of the tempered rule on this projected word even when another line has an unfinished prefix.

In each GL block the portion on a (C') line is part of a single strictly descending word (2). Its canonical segment presentation cannot start another segment there with a smaller initial exponent. The GL multiset thus determines the presentation uniquely. The proof of §4 now gives complete reducibility on the original coarse parabolic, with the actual residual irreducibles just bounded. For each such residual representation, the Jacquet module for the appended GL slots has the specified cuspidal tensor and final tempered representation as a quotient. Indeed there is exactly one copy with the prescribed GL cuspidal support, and other GL supports are separated by Bernstein center projectors. Normalized Frobenius reciprocity embeds the residual representation into the induction of those appended $\delta_-$ and the final tempered member. Each individual appended GL factor is supercuspidal and hence is the only irreducible with its specified supercuspidal support. For the final tempered member, remove each repeated $S_2$ pair by unitary induction with $\mathrm{St}(\delta,2)$ on $\mathrm{GL}_{2d_\delta}$, and each repeated $S_1$ pair with $\delta$ on $\mathrm{GL}_{d_\delta}$, by Atobe Theorem 3.1(4). The remaining parameter is discrete.

### 8.3. The dual group at the positive collision

Take one line in (C') and its original two strings. Until the positive positions down through $3/2$ have been removed, use ordinary undisturbed middle strings as in §5. If the prefix stops there, the two middle $S_2$ strings are a tempered pair. If the $1/2$ letter is also extracted, the remaining central four positions before that extraction form two copies of $\delta\boxtimes S_2$ for the restricted middle arrows. The two $S_2$ operators on these positions may be identified by rescaling and the multiplicity plane has symmetric form, because $\delta\boxtimes S_2$ already has the same self-dual type as the original standard representation. The original two string directions are orthogonal and nondegenerate in that plane. Take paired isotropic directions $e,f$, both with nonzero projections to the longer string. Use the same directions at heights $1/2$ and $-1/2$ under the middle arrow. Denote the resulting four Weil spaces by $e_+,e_-,f_+,f_-$, suppressing the tensor with $\delta$. Opposite signs on paired directions are dual.

Assign $e_+$ to the GL slot for $1/2$, and $f_-$ to its opposite dual. If $-1/2$ is extracted on the original Levi, give it $e_-$ and put $f_+$ in its opposite dual. If the word is unfinished, keep $e_-,f_+$ together in the residual classical space. Its diagonal nilpotent on these two positions is then zero, exactly as for the induction by $\delta_-$ in §8.2. In either case the middle arrows
$$
 e_-\longrightarrow e_+,\qquad f_-\longrightarrow f_+
$$
stay within the corresponding segments when both letters are taken in a single GL block, and otherwise go to strictly earlier blocks. The arrows from the original $-3/2$ position reach both minus spaces, and both plus spaces map to the original $3/2$ position, with nonzero projections. Within the GL block containing the $3/2$ step one retains the $e_+\to3/2$ component exactly when $1/2$ is in that same block, and similarly for the dual component. All other components cross towards earlier blocks. This follows since the $3/2$ step precedes $1/2$ and the $f_+$ space is in the middle or in a dual block. Thus the diagonal nilpotent is the inducing parameter's nilpotent, and every omitted component again has strictly negative degree. The determinant inclusion in §5 proves (1).

For example with the orthogonal $\delta$ of §6 take $\phi=\delta\boxtimes(S_{2x+1}\oplus S_2)$ and the two negative signs for the odd special orthogonal group of dual standard dimension $2(2x+3)$. Its support contains $x+3/2$ copies of $\mathrm{GL}_2$. This is a nonalternating positive collision of arbitrarily high support corank. The argument does not resolve the two positive signs at this collision, other repeated positive heights, or arbitrary discrete series.
