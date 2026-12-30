module

public import MirrorPeriods.Index.Power
public import MirrorPeriods.Index.Counterexamples

/-!
# Unconditional growth of the arithmetic index despite failure of coprimality
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- The geometric identification with the quotient index is in the accompanying paper. -/
def index (n : ℕ) : ℤ := mPrime n / defect n
def constant (n : ℕ) : ℤ := if n%2 = 1 then 4 else 64

theorem index_mul (n : ℕ) : index n * defect n = mPrime n :=
  Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

theorem two_step_bound {n : ℕ} {A B M C : ℤ} (h : 2 ≤ count n)
    (s : Fits (startX n) (row n).mult ((row n).den-1) A B M C) :
    0 < mPrime n ∧ (defect n:ℤ)^8 ≤ C^8 * (mPrime n)^3 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' h
  let e := (row n).start
  have hv : data n = step (exactState (e+1) (k+1)) (startX n) := by
    rw [data, hk, exact_succ]
    rfl
  obtain ⟨w, hw⟩ := product (e+1) (k+1)
  refine s.bound hv (exact_succ (e+1) k) (bounds (e+2) k) hw
    (divides_prod n) (divides_alt n) (Int.natCast_nonneg _) ?_
  rw [m_formula, E_formula]

theorem large (n : ℕ) (hn : 5 ≤ n) :
    0 < mPrime n ∧ (defect n:ℤ)^8 ≤ (constant n)^8 * (mPrime n)^3 := by
  have h : 2 ≤ count n := by
    by_cases hr : n%2 = 1 <;> simp [count, row, hr, odd, even] <;> omega
  by_cases hr : n%2 = 1
  · apply two_step_bound (A := 10) (B := 240) (M := 2) h
    simp only [startX, row, constant, hr, ite_true]
    exact fits_odd
  apply two_step_bound (A := 246) (B := 75000) (M := 17) h
  simp only [startX, row, constant, hr, ite_false]
  exact fits_even

theorem defect_bound (n : ℕ) (hn : 2 ≤ n) :
    0 < mPrime n ∧ (defect n:ℤ)^8 ≤ (constant n)^8 * (mPrime n)^3 := by
  by_cases h : 5 ≤ n
  · exact large n h
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl <;> decide +kernel

theorem growth (n : ℕ) (hn : 2 ≤ n) :
    (mPrime n)^5 ≤ (constant n * index n)^8 := by
  obtain ⟨hp, hd⟩ := defect_bound n hn
  apply Int.le_of_mul_le_mul_left _ (pow_pos hp 3)
  have he : (mPrime n)^8 = (index n)^8 * (defect n:ℤ)^8 := by
    rw [← mul_pow, index_mul]
  linarith only [he, mul_le_mul_of_nonneg_left hd (show 0 ≤ (index n)^8 by positivity)]

end MirrorPeriods.Index
