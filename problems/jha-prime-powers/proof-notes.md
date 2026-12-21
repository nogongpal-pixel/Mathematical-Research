# Verification note on Jha §10 (4)

Let $C_k=\binom{2k}{k}$, let $p>5$ be prime, and let $r\ge1$. Write $S_i(N)$ for the sum from $k=0$ through $N-1$ of the corresponding term below.

| Series | Term |
|---|---|
| VII | $(20k^2+8k+1)C_k^5/(-4096)^k$ |
| VIII | $(820k^2+180k+13)C_k^5/(-2^{20})^k$ |
| IX | $(120k^2+34k+3)C_k^4 C_{2k}/2^{16k}$ |

The proposed higher-truncation formula in Jha §10 (4), p. 30, is specifically the VII entry. Put $D=p^3B_{p-3}$ and $b=7D/6$. In the order VII, VIII, IX, the repository's formula reads

$$
p^{-2r}(S_7(p^r),S_8(p^r),S_9(p^r))
\equiv (1-b,13-b,3+3b)\pmod{p^4}.
$$

Multiplication by $p^{2r}$ gives modulus $p^{2r+4}$ and the requested VII correction $-7p^{2r+3}B_{p-3}/6$. Jha's Theorem 1.3 already gives the three prime-level cases, individually Theorems 4.1, 6.2 and 6.1, respectively. The extension to $r>1$ for VIII and IX is an additional assertion of the repository manuscript. [Jha, Table 1 and §§1.3, 10](https://doi.org/10.5281/zenodo.24769400)

## Prime-level coefficients

Set $m=(p-1)/2$. The finite row identities express the three normalized sums as $V,X,4(X+Y)$, respectively in the order VII, IX, VIII. For each row, separate the central term and positive offsets from the strictly negative offsets. All entries below already include the row's central multiplier. The third line gives $4Y$ so that the VIII recombination is $4X+4Y$.

| Row at level one | Center and positive offsets | Negative offsets | Total modulo $p^4$ |
|---|---:|---:|---:|
| $V$ | $1+7D/12$ | $-7D/4$ | $1-7D/6$ |
| $X$ | $3-7D/4$ | $21D/4$ | $3+7D/2$ |
| $4Y$ | $1-161D/12$ | $-7D/4$ | $1-91D/6$ |

The terminating Pfaff–Saalschütz identity turns the balanced positive sums into products. After expansion, the needed half-range harmonic sums are $H_m^{(2)}\equiv 7pB_{p-3}/3\pmod{p^2}$ and $H_m^{(3)}\equiv-2B_{p-3}\pmod p$. In the $4Y$ row the balanced products give $1+91D/12$. Replacing the two original odd shifts $(-3,-3)$ with $(-1,-5)$ changes the quadratic term. Restoring it adds $6p^3R=-21D\pmod{p^4}$, where

$$
R=\sum_{k=1}^m \frac{C_k^2}{16^k k}\sum_{j=1}^k\frac1{(2j-1)^2}
\equiv-\frac72 B_{p-3}\pmod p.
$$

This is Jha's Lemma 4.6. The extra term explains the coefficient $-161/12$. Recombination gives $4(3+7D/2)+(1-91D/6)=13-7D/6$.

For the strictly negative offsets, the common inverse-binomial moment is $I=\sum_{k=1}^m16^k/(k^3 C_k^2)\equiv-14B_{p-3}\pmod p$. One exact finite identity of Apéry yields $I=5S-4B_{p-3}$ in the prime field, for $S=\sum_{k=1}^m(-1)^k/(k^3 C_k)$. The full and half alternating sums of $(-1)^k C_k/k^2$, multiplied by 15, give $-4pB_{p-3}$ and $56pB_{p-3}$ modulo $p^2$. Reflection gives their unscaled difference $2pS\pmod{p^2}$. Hence $S=-2B_{p-3}\pmod p$ and the stated value of $I$ follows. These agree with Sun's Theorem 1.1, equations (1.1), (1.2) and (1.4). [Z.-W. Sun, Theorem 1.1 and Lemma 2.3](https://arxiv.org/abs/1111.4988)

## Transfer to every exponent

For $N=p^r$ with $r\ge2$, the valuation formulas remove the negative offsets prime to $p$ and the positive offsets whose residue lies above $m$. Splitting the factorial products into multiples of $p$ and intervening units aligns the negative multiples and the surviving positive blocks with the rows for $p^{r-1}$. The harmonic sums of the short products cancel the scaling factors, including the final partial block. Thus the normalized row values are equal modulo $p^4$ at consecutive levels. In the original sums the resulting transfer is

$$
S_i(p^r)\equiv p^{2(r-1)} S_i(p)\pmod{p^{2r+4}}.
$$

The Lean declaration `prime_power_transfer` states this for the explicit binomial summands. The original rational congruence means that the difference is $p^{2r+4}$ times a rational number whose denominator is prime to $p$. The joint theorem `jha_prime_powers` gives the three unnormalized congruences assuming only primality, $p>5$ and $r\ge1$. Replaying it from an empty kernel at trust level zero checked 22,045 declarations. The six-target audit checked 22,054 declarations in total. [Theorem](lean/PPJhaPrimePowers.lean) · [Replay log](verification.txt)
