import PPEntries

/-! Rational factorizations of the three centered rows, and of each positive short block. -/
noncomputable section
namespace Four.Tower.Centered
open Finset

/-- The elementary factors use index t+1 in the even denominator and
2t+1 in the odd denominator. -/
def evenTerm (x : ℚ) (t : ℕ) := 1+x/((t:ℚ)+1)
def oddTerm (x : ℚ) (t : ℕ) := 1+x/((t:ℚ)+1/2)
def binStep (t : ℕ) := ((t:ℚ)+1/2)/((t:ℚ)+1)
def linStep (x : ℚ) (t : ℕ) := ((t:ℚ)+x)/((t:ℚ)+1)

private theorem linear_prod (A : ℚ) (k : ℕ) :
    ∏ i ∈ range (k+1), linStep A i =
      A/((k:ℚ)+1) * ∏ i ∈ range k, evenTerm A i := by
  induction k with
  | zero => simp [linStep]
  | succ k ih =>
    rw [prod_range_succ, ih, prod_range_succ, Nat.cast_succ]
    simp only [linStep,evenTerm,Nat.cast_succ]
    field_simp

private theorem bin_prod (s : ℕ) :
    ∏ i ∈ range s, binStep i = a s := by
  induction s with
  | zero => simp [a,half_zero]
  | succ s ih =>
    rw [prod_range_succ, ih]
    unfold binStep a
    rw [half_step, ← invFac_step s]
    unfold h
    field_simp

def blockTerm (j : Kind) (m : ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  oddTerm (x-beta j*height m) t ^ 2 /
    (evenTerm (x+e₁ j*height m) t * evenTerm (x+e₂ j*height m) t ^ 2)

def negativeTerm (j : Kind) (m : ℕ) (t : ℕ) : ℚ :=
  (evenTerm (-(alpha j*height m)) t * oddTerm (beta j*height m) t ^2)⁻¹

private theorem step_up (j : Kind) (m : ℕ) (x : ℚ) (t : ℕ) :
    num j m (x+t) / den j m (x+t) =
      linStep (x+alpha j*height m) t * binStep t ^2 * blockTerm j m x t := by
  have h₁ : (t:ℚ)+1 ≠ 0 := by positivity
  have h₂ : (t:ℚ)+1/2 ≠ 0 := by positivity
  unfold blockTerm linStep binStep oddTerm evenTerm
  rw [div_pow, ← mul_div_mul_comm, ← mul_div_mul_comm]
  congr 1
  · unfold num
    field_simp; ring
  · unfold den
    field_simp; ring

private theorem step_down (j : Kind) (m t : ℕ) :
    den j m (-(t:ℚ)-1) / num j m (-(t:ℚ)-1) =
      linStep (-(e₁ j*height m)) t * (linStep (-(e₂ j*height m)) t)^2 *
      (binStep t ^2)⁻¹ * negativeTerm j m t := by
  have h₁ : (t:ℚ)+1 ≠ 0 := by positivity
  have h₂ : (t:ℚ)+1/2 ≠ 0 := by positivity
  unfold negativeTerm linStep binStep oddTerm evenTerm
  rw [div_pow, ← mul_div_mul_comm, div_pow, inv_div, ← mul_div_mul_comm, ← one_div,
      ← mul_div_mul_comm]
  rw [show den j m (-(t:ℚ)-1) = -(((t:ℚ)-e₁ j*height m)*((t:ℚ)-e₂ j*height m)^2) by
    unfold den; ring,
    show num j m (-(t:ℚ)-1) = -(((t:ℚ)+1-alpha j*height m)*((t:ℚ)+1/2+beta j*height m)^2) by
      unfold num; ring, neg_div_neg_eq]
  nth_rw 1 [← mul_div_mul_right _ _ (pow_ne_zero 2 h₁)]
  congr 1 <;> field_simp <;> ring

/-- The factor U_N, at the offset k+1, with the starting point translated by x. -/
def shortFactors (j : Kind) (m : ℕ) (x : ℚ) (k : ℕ) : ℚ :=
  (∏ t ∈ range k, evenTerm (x+alpha j*height m) t) *
  ∏ t ∈ range (k+1), blockTerm j m x t

def negativeFactors (j : Kind) (m k : ℕ) : ℚ :=
  (∏ t ∈ range k, evenTerm (-(e₁ j*height m)) t) *
  (∏ t ∈ range k, evenTerm (-(e₂ j*height m)) t)^2 *
  ∏ t ∈ range (k+1), negativeTerm j m t

private theorem positive_shift (j : Kind) (m x i : ℕ) (hs : x+i ≤ m) :
    entry j m (m+(x+i)) / entry j m (m+x) =
      ∏ t ∈ range i, num j m ((x:ℚ)+t) / den j m ((x:ℚ)+t) := by
  have H := entry_ne j m m (by omega)
  have hx := entry_ne j m (m+x) (by omega)
  have hu := positive_product j m (x+i) hs
  rw [prod_range_add, ← positive_product j m x (by omega)] at hu
  simp only [Nat.cast_add] at hu
  apply (div_eq_iff hx).mpr
  field_simp at hu
  linear_combination hu

/-- Exact short-block product, valid for all three factorial rows. -/
theorem positive_factor_at (j : Kind) (m x k : ℕ) (hs : x+(k+1) ≤ m) :
    entry j m (m+(x+(k+1))) / entry j m (m+x) =
      ((x:ℚ)+alpha j*height m)/((k:ℚ)+1) * a (k+1)^2 * shortFactors j m x k := by
  rw [positive_shift j m x (k+1) hs]
  simp only [step_up, prod_mul_distrib, prod_pow, linear_prod, bin_prod, shortFactors]
  ring

/-- Positive part of the centered factorization at s=k+1. -/
theorem positive_factor (j : Kind) (m k : ℕ) (hs : k+1 ≤ m) :
    entry j m (m+(k+1)) / entry j m m =
      (alpha j*height m)/((k:ℚ)+1) * a (k+1)^2 * shortFactors j m 0 k := by
  simpa using positive_factor_at j m 0 k (by simpa)

/-- Negative part of the centered factorization at -s=-(k+1). -/
theorem negative_factor (j : Kind) (m k : ℕ) (hs : k+1 ≤ m) :
    entry j m (m-(k+1)) / entry j m m =
      (-(e₁ j*height m)/((k:ℚ)+1)) *
      (-(e₂ j*height m)/((k:ℚ)+1))^2 *
      (a (k+1)^2)⁻¹ * negativeFactors j m k := by
  rw [negative_product j m (k+1) hs]
  simp only [step_down, prod_mul_distrib, prod_inv_distrib, prod_pow, linear_prod, bin_prod,
    negativeFactors]
  ring

end Four.Tower.Centered
