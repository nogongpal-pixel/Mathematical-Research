import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Guo–Schlosser fourth-power congruence: the reflection and cancellation

At a primitive root write A = Q⁻ᴹ. The factors g are the factors of the
Pochhammer ratio raised to the d-th power, with an extra Q^(D+1). Opposite
factors multiply to 1. If M is odd, the middle one equals 1 because n is
even and Q^(n/2) = −1. This proves the weight reflection without dividing
by the q-integer, which can vanish. Inversion of the third logarithmic
derivative gives a symmetric correction, so its weighted sum vanishes.

The theorem Local.both concerns the two truncations in the local ring R.
It explicitly assumes the terminating identities for u = 0, 1 and the
two termwise Taylor expansions in Local.Input. It does not construct
these expansions or derive the identities from a summation formula.
-/

namespace Four.Reflection
noncomputable section
open Finset

variable {K : Type*} [Field K] {Q : K} {n d D M : ℕ}

/-- Arithmetic and primitive-root conditions used by the reflection. -/
structure Data (Q : K) (n d D M : ℕ) : Prop where
  low : 5 ≤ d
  odd : Odd d
  small : M < n
  diff : Odd (n-M)
  balance : (M+1)*d = 2*(D+1)+n*(d-2)
  root : Q^n = 1
  prim : ∀ t : ℕ, 0 < t → t < n → Q^t ≠ 1

/-- Eliminate the integer parameter r. The equations here are dL = 2n+r,
2D = d−r−2, and M+L=n. -/
theorem of_parameters {r : ℤ} {L : ℕ} (hd : 5 ≤ d) (ho : Odd d)
    (hL : (d:ℤ)*L = 2*n+r) (hD : 2*(D:ℤ) = d-r-2)
    (hM : M+L = n) (hQ : Q^n = 1) (hp : ∀ t : ℕ, 0 < t → t < n → Q^t ≠ 1) :
    Data Q n d D M := by
  have he : d*L + 2*(D+1) = 2*n+d := by
    have hz : ((d*L : ℕ):ℤ) = 2*n+r := by rw [Nat.cast_mul, hL]
    omega
  have hl : Odd L := by
    have hd1 := Nat.odd_iff.mp ho
    have hdl : Odd (d*L) := Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp hdl).2
  have hl1 := Nat.odd_iff.mp hl
  refine ⟨hd, ho, by omega, by rwa [show n-M=L by omega], ?_, hQ, hp⟩
  have hprod : d*M+d*L = n*d := by rw [← mul_add, hM, mul_comm]
  have hlt : n*2 ≤ n*d := Nat.mul_le_mul_left n (by omega)
  rw [add_mul, one_mul, mul_comm M d, Nat.mul_sub]
  omega

lemma Data.ne (a : Data Q n d D M) : Q ≠ 0 := by
  intro hz
  have h := a.root
  rw [hz, zero_pow (Nat.zero_lt_of_lt a.small).ne'] at h
  exact zero_ne_one h

private lemma mirror {T : Type*} (f : ℕ → T)
    (mid : ∀ j, M = 2*j+1 → f j = f (j+1))
    (step : ∀ j, j+1 < M-j → f (j+1) = f (M-(j+1)) → f j = f (M-j))
    (k : ℕ) (hk : k ≤ M) : f (M-k) = f k := by
  have aux : ∀ j ≤ M/2, f j = f (M-j) := by
    intro j hj
    refine Nat.decreasingInduction (motive := fun i _ => f i = f (M-i))
      (fun i hi ih => step i (by omega) ih) ?_ hj
    ·
      dsimp only
      by_cases he : M = 2*(M/2)
      · rw [show M-M/2 = M/2 by omega]
      rw [show M-M/2 = M/2+1 by omega]
      exact mid _ (by omega)
  by_cases hl : k ≤ M/2
  · exact (aux k hl).symm
  simpa only [Nat.sub_sub_self hk] using aux (M-k) (by omega)

def g (Q : K) (d D M j : ℕ) :=
  Q^(D+1) * ((1-(Q^(M-j))⁻¹)/(1-Q^(j+1)))^d

private lemma ratio_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    (1-a⁻¹)/(1-b) * ((1-b⁻¹)/(1-a)) = (a*b)⁻¹ := by
  have hu := sub_ne_zero.mpr ha1.symm
  have hv := sub_ne_zero.mpr hb1.symm
  field_simp
  ring

lemma pair (a : Data Q n d D M) (j : ℕ) (hj : j < M) :
    g Q d D M j * g Q d D M (M-(j+1)) = 1 := by
  have hM := a.small
  unfold g
  rw [Nat.sub_sub_self (show j+1 ≤ M by omega), show M-(j+1)+1 = M-j by omega,
      mul_mul_mul_comm, ← mul_pow _ _ d, ratio_mul (pow_ne_zero _ a.ne) (pow_ne_zero _ a.ne)
        (a.prim _ (by omega) (by omega)) (a.prim _ (by omega) (by omega)),
      ← pow_add Q (M-j), show M-j+(j+1)=M+1 by omega, inv_pow, ← pow_mul, a.balance,
      pow_add Q (2*(D+1)), pow_mul Q n, a.root, one_pow, mul_one, mul_comm 2 (D+1), pow_mul, sq]
  exact mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ a.ne) (pow_ne_zero _ a.ne))

lemma middle (a : Data Q n d D M) (j : ℕ) (hj : M=2*j+1) :
    g Q d D M j = 1 := by
  have hs := a.small
  have ho := Nat.odd_iff.mp a.diff
  have hn : n/2*2 = n := by omega
  have hhalf : Q^(n/2) = -1 := by
    have hh : (Q^(n/2))^2 = 1 := by rw [← pow_mul, hn, a.root]
    exact (sq_eq_one_iff.mp hh).resolve_left (a.prim _ (by omega) (by omega))
  have hp : (j+1)*d = D+1+n/2*(d-2) := by
    have e := a.balance
    rw [show M+1=2*(j+1) by omega, mul_assoc, ← hn] at e
    rw [mul_comm (n/2) 2, mul_assoc 2 (n/2)] at e
    omega
  have hr : (1-(Q^(j+1))⁻¹)/(1-Q^(j+1)) = -(Q^(j+1))⁻¹ := by
    have hu := sub_ne_zero.mpr (a.prim (j+1) (by omega) (by omega)).symm
    have hQ := a.ne
    field_simp
    ring
  have odd : Odd (d-2) := by
    have := Nat.odd_iff.mp a.odd
    have := a.low
    exact Nat.odd_iff.mpr (by omega)
  unfold g
  rw [show M-j=j+1 by omega, hr, a.odd.neg_pow, inv_pow, ← pow_mul, hp,
      pow_add Q (D+1), pow_mul Q (n/2), hhalf, odd.neg_one_pow, mul_neg_one, inv_neg, neg_neg]
  exact mul_inv_cancel₀ (pow_ne_zero _ a.ne)

lemma prod_mirror (a : Data Q n d D M) (k : ℕ) (hk : k ≤ M) :
    ∏ i ∈ range (M-k), g Q d D M i = ∏ i ∈ range k, g Q d D M i := by
  apply mirror (fun t => ∏ i ∈ range t, g Q d D M i) _ _ _ hk
  · intro j hj
    dsimp only
    rw [prod_range_succ, middle a j hj, mul_one]
  · intro j hj ih
    dsimp only at ih ⊢
    rw [show M-j=M-(j+1)+1 by omega, prod_range_succ, ← ih, prod_range_succ,
      mul_assoc, pair a j (by omega), mul_one]

/-- The value of the unshifted weight at the root (A = Q⁻ᴹ). -/
def weight (z Q : K) (d D M k : ℕ) :=
  (1-(Q^M)⁻¹*Q^(2*k))/(1-z) * Q^(D*k) *
    (∏ j ∈ range k, (1-(Q^(M-j))⁻¹)/(1-Q^(j+1)))^d

private lemma weight_eq (a : Data Q n d D M) (z : K) (k : ℕ) (hk : k ≤ M) :
    weight z Q d D M k =
    (Q^(M-k)-Q^k)/((1-z)*Q^M) * ∏ j ∈ range k, g Q d D M j := by
  unfold weight g
  rw [prod_mul_distrib, prod_const, card_range, ← prod_pow, ← pow_mul,
    add_mul, one_mul, pow_add Q (D*k), ← mul_assoc, ← mul_assoc]
  congr 1
  have H : 1-(Q^M)⁻¹*Q^(2*k) = (Q^(M-k)-Q^k)*Q^k/Q^M := by
    apply (eq_div_iff (pow_ne_zero _ a.ne)).mpr
    rw [sub_mul, one_mul, mul_comm ((Q^M)⁻¹), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ a.ne),
      mul_one, sub_mul, ← pow_add, Nat.sub_add_cancel hk, ← pow_add, two_mul]
  rw [H, div_div, mul_comm (Q^M) (1-z)]
  ring

theorem weight_reflection (a : Data Q n d D M) (z : K) (k : ℕ) (hk : k ≤ M) :
    weight z Q d D M (M-k) = -weight z Q d D M k := by
  rw [weight_eq a z _ (Nat.sub_le _ _), weight_eq a z k hk, prod_mirror a k hk,
    Nat.sub_sub_self hk, ← neg_sub (Q^(M-k)), neg_div, neg_mul]

/-- Third logarithmic derivative of 1−z with respect to log z. -/
def f₃ (z : K) := -z*(1+z)/(1-z)^3

lemma inversion (z : K) (hz : z ≠ 0) (h1 : z ≠ 1) : f₃ z⁻¹ = -f₃ z := by
  unfold f₃
  have hu := sub_ne_zero.mpr h1.symm
  have hv : (1 : K) - z⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr h1).symm
  rw [← neg_div, div_eq_div_iff (pow_ne_zero _ hv) (pow_ne_zero _ hu)]
  field_simp
  ring

def B₃ (Q : K) (M k : ℕ) :=
  ∑ j ∈ range k, (f₃ ((Q^(M-j))⁻¹) + f₃ (Q^(j+1)))

theorem cubic_reflection (a : Data Q n d D M) (k : ℕ) (hk : k ≤ M) :
    B₃ Q M (M-k) = B₃ Q M k := by
  have hM := a.small
  apply mirror (B₃ Q M) _ _ _ hk
  · intro j hj
    unfold B₃
    rw [sum_range_succ, show M-j=j+1 by omega,
      inversion _ (pow_ne_zero _ a.ne) (a.prim _ (by omega) (by omega)), neg_add_cancel, add_zero]
  · intro j hj ih
    unfold B₃ at ih ⊢
    rw [show M-j=M-(j+1)+1 by omega, sum_range_succ, ← ih, sum_range_succ,
      Nat.sub_sub_self (show j+1 ≤ M by omega), show M-(j+1)+1=M-j by omega,
      inversion (Q^(M-j)) (pow_ne_zero _ a.ne) (a.prim _ (by omega) (by omega)),
      inversion (Q^(j+1)) (pow_ne_zero _ a.ne) (a.prim _ (by omega) (by omega))]
    ring

theorem cubic_cancels [CharZero K] (a : Data Q n d D M) (z : K) :
    ∑ k ∈ range (M+1), weight z Q d D M k * B₃ Q M k = 0 := by
  let f := fun k => weight z Q d D M k * B₃ Q M k
  have h : (∑ k ∈ range (M+1), f k) = -(∑ k ∈ range (M+1), f k) := by
    conv_lhs => rw [← sum_range_reflect f (M+1)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun k hk => ?_)
    have hle := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [f, Nat.add_sub_cancel, weight_reflection a z k hle, cubic_reflection a k hle, neg_mul]
  have h0 : (2:K)*(∑ k ∈ range (M+1), f k) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact h
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

/-- Power sums of the shifts 0, 2−d, 1+u, 1−u and d−4 additional ones. -/
def shifts (d u j : ℕ) : ℚ :=
  (0:ℚ)^j + (2-(d:ℚ))^j + (1+(u:ℚ))^j + (1-(u:ℚ))^j + ((d:ℚ)-4)

lemma first_zero (d u : ℕ) : shifts d u 1 = 0 := by unfold shifts; ring
lemma quadratic_diff (d : ℕ) : shifts d 1 2 / 2 = shifts d 0 2 / 2 + 1 := by
  unfold shifts
  norm_num
  ring

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def c₂ (R : Type*) [CommRing R] [Algebra ℚ R] (d u : ℕ) : R :=
  algebraMap ℚ R (shifts d u 2 / 2)
def c₃ (R : Type*) [CommRing R] [Algebra ℚ R] (d u : ℕ) : R :=
  algebraMap ℚ R (shifts d u 3 / 6)

/-- The input identities and termwise Taylor expansions. R can be the local
power-series ring in x. The evaluation at x = 0 is denoted by ev. -/
structure Jets (ev : R →+* K) (x : R) (z Q : K) (d D M : ℕ)
    (W U V : ℕ → R) (T : ℕ → ℕ → R) : Prop where
  kernel : ∀ a : R, ev a = 0 → x ∣ a
  value : ∀ k ≤ M, ev (W k) = weight z Q d D M k
  cubic : ∀ k ≤ M, ev (V k) = B₃ Q M k
  terminating : ∀ u ≤ 1, (∑ k ∈ range (M+1), T u k) = 0
  jet : ∀ u ≤ 1, ∀ k ≤ M, x^4 ∣ T u k -
    (W k + c₂ R d u*x^2*(W k*U k) + c₃ R d u*x^3*(W k*V k))

variable [CharZero K] {ev : R →+* K} {x : R} {z : K}
    {W U V : ℕ → R} {T : ℕ → ℕ → R}

theorem cubic_order (a : Data Q n d D M) (b : Jets ev x z Q d D M W U V T) (u : ℕ) :
    x^4 ∣ c₃ R d u * x^3 * ∑ k ∈ range (M+1), W k*V k := by
  have h : x ∣ ∑ k ∈ range (M+1), W k*V k := by
    apply b.kernel
    rw [map_sum, ← cubic_cancels a z]
    refine sum_congr rfl (fun k hk => ?_)
    have hle := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [map_mul, b.value k hle, b.cubic k hle]
  rw [show 4 = 3+1 by rfl, pow_succ, mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) h) _

lemma quadratic_order (a : Data Q n d D M) (b : Jets ev x z Q d D M W U V T)
    (u : ℕ) (hu : u ≤ 1) :
    x^4 ∣ (∑ k ∈ range (M+1), W k) +
      c₂ R d u * (x^2 * ∑ k ∈ range (M+1), W k*U k) := by
  have h := dvd_sum (s := range (M+1)) (fun k hk =>
    b.jet u hu k (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [sum_sub_distrib, b.terminating u hu, zero_sub, dvd_neg,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have e := dvd_sub h (cubic_order a b u)
  rw [add_sub_cancel_right, mul_assoc] at e
  exact e

/-- Two specializations eliminate the common quadratic correction. -/
theorem positive_congruence (a : Data Q n d D M) (b : Jets ev x z Q d D M W U V T) :
    x^4 ∣ ∑ k ∈ range (M+1), W k := by
  have h₀ := quadratic_order a b 0 (by decide)
  have h₁ := quadratic_order a b 1 (by decide)
  have hc : c₂ R d 1 = c₂ R d 0 + 1 := by
    unfold c₂
    rw [quadratic_diff, map_add, map_one]
  rw [hc, add_mul, one_mul, ← add_assoc] at h₁
  have he := dvd_sub h₁ h₀
  rw [add_sub_cancel_left] at he
  have hs := dvd_sub h₀ (dvd_mul_of_dvd_right he (c₂ R d 0))
  rwa [add_sub_cancel_right] at hs

/-- Extension to the upper bound n−1 when each extra term contains a d-th
power whose base vanishes at x = 0. -/
theorem positive_long (a : Data Q n d D M) (b : Jets ev x z Q d D M W U V T)
    (tail : ∀ k, M < k → k < n → ∃ y : R, ev y = 0 ∧ y^d ∣ W k) :
    x^4 ∣ ∑ k ∈ range n, W k := by
  have hs := a.small
  conv_rhs => rw [← Nat.add_sub_of_le (show M+1 ≤ n by omega), sum_range_add]
  apply dvd_add (positive_congruence a b)
  refine dvd_sum (fun k hk => ?_)
  have hlt := mem_range.mp hk
  obtain ⟨y,hy,hd⟩ := tail (M+1+k) (by omega) (by omega)
  have hl := a.low
  exact dvd_trans (pow_dvd_pow x (show 4 ≤ d by omega))
    (dvd_trans (pow_dvd_pow_of_dvd (b.kernel y hy) d) hd)

namespace Local

/-- In R, q is the original variable, A = q^r, C = 1/(1-q).
B j and N j represent reciprocals of denominator and numerator factors. -/
def W₀ (q A C : R) (B : ℕ → R) (d D k : ℕ) :=
  (1-A*(q^d)^(2*k))*C * (q^d)^(D*k) *
    (∏ j ∈ range k, (1-A*(q^d)^j)*B j)^d

def U₀ (q A : R) (B N : ℕ → R) (d k : ℕ) :=
  ∑ j ∈ range k, (-(A*(q^d)^j)*(N j)^2 + (q^d)^(j+1)*(B j)^2)

def V₀ (q A : R) (B N : ℕ → R) (d k : ℕ) :=
  ∑ j ∈ range k, (-(A*(q^d)^j)*(1+A*(q^d)^j)*(N j)^3 +
    (-((q^d)^(j+1)))*(1+(q^d)^(j+1))*(B j)^3)

/-- The input identities are exactly the two terminating sums and the
termwise Taylor expansions. The other fields specify the local coordinates,
reciprocals and evaluation map. -/
structure Input (ev : R →+* K) (x q A C : R) (Q : K) (B N : ℕ → R)
    (n d D M : ℕ) (T : ℕ → ℕ → R) : Prop where
  kernel : ∀ a : R, ev a = 0 → x ∣ a
  base : ev (q^d) = Q
  start : ev A = (Q^M)⁻¹
  one : (1-q)*C = 1
  lower : ∀ j : ℕ, j+1 < n → (1-(q^d)^(j+1))*B j = 1
  upper : ∀ j < M, (1-A*(q^d)^j)*N j = 1
  terminating : ∀ u ≤ 1, (∑ k ∈ range (M+1), T u k) = 0
  jet : ∀ u ≤ 1, ∀ k ≤ M, x^4 ∣ T u k -
    (W₀ q A C B d D k + c₂ R d u*x^2*(W₀ q A C B d D k*U₀ q A B N d k) +
      c₃ R d u*x^3*(W₀ q A C B d D k*V₀ q A B N d k))

variable {q A C : R} {B N : ℕ → R}

omit [CharZero K] in
theorem toJets (a : Data Q n d D M) (b : Input ev x q A C Q B N n d D M T) :
    Jets ev x (ev q) Q d D M (W₀ q A C B d D) (U₀ q A B N d) (V₀ q A B N d) T := by
  have hs := a.small
  have he : ∀ j < M, ev (A*(q^d)^j) = (Q^(M-j))⁻¹ := by
    intro j hj
    rw [map_mul, b.start, map_pow, b.base, inv_mul_eq_div,
      div_eq_iff (pow_ne_zero _ a.ne)]
    conv_rhs => rhs; rw [← Nat.sub_add_cancel (show j ≤ M by omega), pow_add]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ a.ne), one_mul]
  have hb : ∀ j < M, ev (B j) = (1-Q^(j+1))⁻¹ := by
    intro j hj
    have e := congrArg ev (b.lower j (by omega))
    rw [map_mul, map_sub, map_pow, b.base, map_one] at e
    exact eq_inv_of_mul_eq_one_right e
  have hn : ∀ j < M, ev (N j) = (1-(Q^(M-j))⁻¹)⁻¹ := by
    intro j hj
    have e := congrArg ev (b.upper j hj)
    rw [map_mul, map_sub, he j hj, map_one] at e
    exact eq_inv_of_mul_eq_one_right e
  have hc : ev C = (1-ev q)⁻¹ := by
    have e := congrArg ev b.one
    rw [map_mul, map_sub, map_one] at e
    exact eq_inv_of_mul_eq_one_right e
  refine ⟨b.kernel, ?_, ?_, b.terminating, b.jet⟩
  · intro k hk
    unfold W₀ weight
    rw [map_mul, map_mul, map_mul, map_sub, map_one, map_mul, b.start, map_pow,
      b.base, hc, map_pow, b.base, map_pow, map_prod, div_eq_mul_inv]
    congr 2
    refine prod_congr rfl (fun j hj => ?_)
    have hlt := lt_of_lt_of_le (mem_range.mp hj) hk
    rw [map_mul, map_sub, map_one, he j hlt, hb j hlt, div_eq_mul_inv]
  · intro k hk
    unfold V₀ B₃
    rw [map_sum]
    refine sum_congr rfl (fun j hj => ?_)
    have hlt := lt_of_lt_of_le (mem_range.mp hj) hk
    have ea := he j hlt
    rw [map_mul, map_pow, b.base] at ea
    simp only [f₃, map_add, map_mul, map_neg, map_pow, map_one, b.base,
      ea, hn j hlt, hb j hlt, div_eq_mul_inv, inv_pow]

/-- Both truncations for the local finite products, conditional on Input. -/
theorem both (a : Data Q n d D M) (b : Input ev x q A C Q B N n d D M T) :
    (x^4 ∣ ∑ k ∈ range (M+1), W₀ q A C B d D k) ∧
    (x^4 ∣ ∑ k ∈ range n, W₀ q A C B d D k) := by
  have bj := toJets a b
  refine ⟨positive_congruence a bj, positive_long a bj ?_⟩
  intro k hk _
  refine ⟨1-A*(q^d)^M, ?_, ?_⟩
  · rw [map_sub, map_one, map_mul, b.start, map_pow, b.base,
      inv_mul_cancel₀ (pow_ne_zero _ a.ne), sub_self]
  · unfold W₀
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow_of_dvd
    exact dvd_trans (dvd_mul_right _ (B M))
      (dvd_prod_of_mem (fun j => (1-A*(q^d)^j)*B j) (mem_range.mpr hk))

end Local
end
end Four.Reflection
