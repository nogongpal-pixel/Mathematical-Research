import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

/-!
An integral certificate for the cusp inequality in the Radu application.
The argument also covers x = y = 0.
-/

namespace MST87

/-- Twelve times the six-term sum, before division by 24m. -/
def cuspNumerator (x y : ℕ) : ℤ :=
  12 * 503 * (Nat.gcd (1*x) y : ℤ)^2 -
  6 * 248 * (Nat.gcd (2*x) y : ℤ)^2 +
  4 * 3 * (Nat.gcd (3*x) y : ℤ)^2 -
  3 * (Nat.gcd (4*x) y : ℤ)^2 -
  2 * 3 * (Nat.gcd (6*x) y : ℤ)^2 +
  (Nat.gcd (12*x) y : ℤ)^2

private theorem gcd_scale (x y d : ℕ) (hd : d ∣ 12) :
    Nat.gcd (d*x) y =
      Nat.gcd d (Nat.gcd 12 (y / Nat.gcd x y)) * Nat.gcd x y :=
  let g := Nat.gcd x y
  calc
    Nat.gcd (d*x) y = Nat.gcd (Nat.gcd (d*x) (d*y)) y :=
      (Nat.gcd_assoc _ _ _).symm ▸ (congrArg (Nat.gcd (d*x)) (Nat.gcd_mul_left_left d y)).symm
    _ = Nat.gcd (d*g) y := congrArg (fun z => Nat.gcd z y) (Nat.gcd_mul_left d x y)
    _ = Nat.gcd (d*g) ((y/g)*g) :=
      congrArg (Nat.gcd (d*g)) (Nat.div_mul_cancel (Nat.gcd_dvd_right x y)).symm
    _ = Nat.gcd d (y/g) * g := Nat.gcd_mul_right d g (y/g)
    _ = Nat.gcd d (Nat.gcd 12 (y/g)) * g := by rw [← Nat.gcd_assoc, Nat.gcd_eq_left hd]

/-- Factor the six-term sum into a square and one of six possible values. -/
theorem cusp_factor (x y : ℕ) :
    cuspNumerator x y =
      cuspNumerator 1 (Nat.gcd 12 (y / Nat.gcd x y)) * (Nat.gcd x y : ℤ)^2 := by
  unfold cuspNumerator
  simp only [gcd_scale x y 1 ⟨12, rfl⟩, gcd_scale x y 2 ⟨6, rfl⟩,
    gcd_scale x y 3 ⟨4, rfl⟩, gcd_scale x y 4 ⟨3, rfl⟩, gcd_scale x y 6 ⟨2, rfl⟩,
    gcd_scale x y 12 ⟨1, rfl⟩, mul_one, Nat.cast_mul]
  ring

private theorem cusp_small : ∀ h : Fin 13, 0 ≤ cuspNumerator 1 h := by decide

/-- Nonnegativity holds for arbitrary natural arguments, including zero. -/
theorem cusp_nonneg (x y : ℕ) : 0 ≤ cuspNumerator x y :=
  let h : Fin 13 := ⟨Nat.gcd 12 (y / x.gcd y),
    Nat.lt_succ_of_le (Nat.gcd_le_left _ (Nat.succ_pos 11))⟩
  (cusp_factor x y).symm ▸ mul_nonneg (cusp_small h) (sq_nonneg (x.gcd y : ℤ))

/-- A term inside Radu's minimum for m = 882, with x = |a + λc| and y = |mc|. -/
def cuspTerm (x y : ℕ) : ℚ := (1 / 24) * (
  503 * (Nat.gcd (1*x) y : ℚ)^2 / (1*882) -
  248 * (Nat.gcd (2*x) y : ℚ)^2 / (2*882) +
  3 * (Nat.gcd (3*x) y : ℚ)^2 / (3*882) -
  (Nat.gcd (4*x) y : ℚ)^2 / (4*882) -
  3 * (Nat.gcd (6*x) y : ℚ)^2 / (6*882) +
  (Nat.gcd (12*x) y : ℚ)^2 / (12*882))

theorem cuspTerm_eq (x y : ℕ) :
    cuspTerm x y = (cuspNumerator x y : ℚ) / (12 * 24 * 882) := by
  unfold cuspTerm cuspNumerator
  push_cast
  ring

theorem cuspTerm_nonneg (x y : ℕ) : 0 ≤ cuspTerm x y :=
  (cuspTerm_eq x y).symm ▸ div_nonneg (Int.cast_nonneg.mpr (cusp_nonneg x y)) (by norm_num)

/-- Radu's cusp quantity with κ = 1, allowing a signed first column. -/
def cuspMinimum (a c : ℤ) : ℚ :=
  (Finset.range 882).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos 881)⟩
    (fun i => cuspTerm (a + (i : ℤ) * c).natAbs (882 * c).natAbs)

theorem cusp_minimum_nonneg (a c : ℤ) : 0 ≤ cuspMinimum a c :=
  Finset.le_inf' _ _ (fun _ _ => cuspTerm_nonneg _ _)

end MST87

