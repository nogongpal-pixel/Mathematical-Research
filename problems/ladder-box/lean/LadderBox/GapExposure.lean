import LadderBox.GapChange
import Mathlib.Order.Interval.Finset.Fin

/-!
# The rates in the product of exponential gap densities
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n : ℕ} (b : Bool) (k : ℕ) {g : Gap n → ℝ} (hg : ∀ a, 0 ≤ g a)

include hg in
theorem abs_position_sum (i : Fin n) :
    |position g b k i| = ∑ a ∈ posPath b k i ∪ negPath b k i, g a :=
  if hi : i.val < k then by
    simp [position, (posPath_empty b k).mpr hi, abs_of_nonneg (sum_nonneg fun a _ => hg a)]
  else by
    simp [position, (negPath_empty b k).mpr (le_of_not_gt hi),
      abs_of_nonneg (sum_nonneg fun a _ => hg a)]

theorem gap_exposure (a : Gap n) :
    (univ.filter fun i : Fin n => a ∈ posPath b k i ∪ negPath b k i) =
      if a.1 = b then (if a.2.val < k then Iic a.2 else Ici a.2) else ∅ :=
  Finset.ext fun i =>
    if hb : a.1 = b then
      if hk : a.2.val < k then by simp [hb, hk, not_le.mpr hk]
      else by simp [hb, hk, le_of_not_gt hk]
    else by simp [hb]

theorem gap_multiplicity (g : Gap n → ℝ) (a : Gap n) :
    (∑ i : Fin n, if a ∈ posPath b k i ∪ negPath b k i then g a else 0) =
      if a.1 = b then
        (if a.2.val < k then (a.2.val : ℝ) + 1 else (n : ℝ) - a.2.val) * g a
      else 0 := by
  rw [← sum_filter, gap_exposure, sum_const, nsmul_eq_mul]
  split_ifs <;> simp [Fin.card_Iic, Fin.card_Ici, Nat.cast_sub a.2.isLt.le]

include hg in
theorem sum_abs_position :
    ∑ i, |position g b k i| =
      ∑ a : Gap n, if a.1 = b then
        (if a.2.val < k then (a.2.val : ℝ) + 1 else (n : ℝ) - a.2.val) * g a
      else 0 :=
  calc
    _ = ∑ i : Fin n, ∑ a : Gap n,
        if a ∈ posPath b k i ∪ negPath b k i then g a else 0 :=
      sum_congr rfl fun i _ => by
        rw [abs_position_sum b k hg, ← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun a _ => gap_multiplicity b k g a

include hg in
/-- Combined logarithmic exponent in a sector with k and p negative sites. -/
theorem laplace_exponent (p : ℕ) :
    (∑ i, |position g false k i|) + (∑ i, |position g true p i|) =
      ∑ a : Gap n, (if a.2.val < (if a.1 then p else k) then
        (a.2.val : ℝ) + 1 else (n : ℝ) - a.2.val) * g a :=
  by
    rw [sum_abs_position false k hg, sum_abs_position true p hg, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by cases ha : a.1 <;> simp

open MeasureTheory

/-- The two Laplace weights become a product of exponential factors at
the rates of section 3. No normalizing constants are included here. -/
theorem spacing_laplace_integral {k p : ℕ} (hk : k ≤ n) (hp : p ≤ n)
    (f : (Gap n → ℝ) → ℝ) :
    (∫ x in logSector (fun b => if b then p else k) n,
      Real.exp (-((∑ i, |x (false, i)|) + ∑ i, |x (true, i)|)) * f x) =
    ∫ v in positiveGaps n, (∏ a : Gap n,
      Real.exp (-((if a.2.val < (if a.1 then p else k) then
        (a.2.val : ℝ) + 1 else (n : ℝ) - a.2.val) * v a))) *
        f (reconstruct (fun b => if b then p else k) n v) :=
  have hc : ∀ b : Bool, (if b then p else k) ≤ n := fun b => by cases b <;> assumption
  by
    rw [spacing_integral hc]
    exact setIntegral_congr_fun (positiveGaps_measurable n) fun v hv => by
      have hv' : ∀ a, 0 ≤ v a := fun a => le_of_lt (Set.mem_univ_pi.mp hv a)
      simp only [reconstruct_apply, Bool.false_eq_true, ↓reduceIte, laplace_exponent k hv' p,
        ← sum_neg_distrib, Real.exp_sum]

end LadderBox.OrderedGaps
