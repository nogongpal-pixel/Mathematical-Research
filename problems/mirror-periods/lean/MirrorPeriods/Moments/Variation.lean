module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# One change of sign and finite Abel averages

A lower level, once crossed downwards, stays crossed. Multiplying a
geometric parameter by a number in (0,1] puts more weight on the initial
block. We include the missing geometric tail in the comparison.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def Crossing (N : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → j < N → f i < 0 → f j ≤ 0

theorem cut {N : ℕ} {f : ℕ → ℝ} (h : Crossing N f) :
    ∃ k ≤ N, (∀ i < k, 0 ≤ f i) ∧ ∀ i, k ≤ i → i < N → f i ≤ 0 := by
  classical
  by_cases ht : ∃ i < N, f i < 0
  · exact ⟨Nat.find ht, (Nat.find_spec ht).1.le,
      fun i hi => le_of_not_gt fun hf =>
        Nat.find_min ht hi ⟨hi.trans (Nat.find_spec ht).1, hf⟩,
      fun i hi hn => h _ i hi hn (Nat.find_spec ht).2⟩
  exact ⟨N, le_rfl, fun i hi => le_of_not_gt fun hf => ht ⟨i, hi, hf⟩,
    fun _ hi hn => (hn.not_ge hi).elim⟩

theorem weighted {N : ℕ} {f : ℕ → ℝ} (h : Crossing N f)
    {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ k ≤ N, s^k * (∑ i ∈ range N, f i * x^i) ≤
      ∑ i ∈ range N, f i * (s*x)^i := by
  obtain ⟨k, hk, h₁, h₂⟩ := cut h
  refine ⟨k, hk, ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_pow, mul_left_comm]
  exact (lt_or_ge i k).elim
    (fun h' => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hs.le hs' h'.le) (pow_nonneg hx.le _)) (h₁ _ h'))
    (fun h' => mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hs.le hs' h') (pow_nonneg hx.le _)) (h₂ _ h' (mem_range.mp hi)))

def abel (N : ℕ) (l : ℕ → ℝ) (x : ℝ) := (1-x) * ∑ i ∈ range N, l i * x^i

theorem abel_shift (N : ℕ) (l : ℕ → ℝ) (x c : ℝ) :
    abel N l x - c =
    (1-x) * (∑ i ∈ range N, (l i - c)*x^i) - c * x^N := by
  rw [abel, sum_congr (s₁ := range N) (s₂ := range N)
    (f := fun i => (l i - c)*x^i) rfl (fun i _ => sub_mul (l i) c (x^i)), sum_sub_distrib,
    ← mul_sum, mul_sub, mul_left_comm (1-x) c, mul_neg_geom_sum]
  ring

theorem abel_ge {N : ℕ} {l : ℕ → ℝ} {c x y : ℝ}
    (h : Crossing N (fun i => l i - c)) (hc : 0 ≤ c)
    (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) (he : c ≤ abel N l x) :
    c ≤ abel N l y := by
  have hx' : 0 < x := hy.trans_le hyx
  have hs : 0 < y / x := div_pos hy hx'
  have hs' := (div_le_one hx').mpr hyx
  obtain ⟨k, hk, ht⟩ := weighted h hx' hs hs'
  rw [div_mul_cancel₀ _ hx'.ne'] at ht
  rw [← sub_nonneg, abel_shift, sub_nonneg] at he ⊢
  have hn := nonneg_of_mul_nonneg_right ((show 0 ≤ c*x^N by positivity).trans he) (sub_pos.mpr hx)
  calc
    c*y^N = (y/x)^N * (c*x^N) := by
      rw [mul_left_comm, ← mul_pow, div_mul_cancel₀ _ hx'.ne']
    _ ≤ (y/x)^k * ((1-x) * ∑ i ∈ range N, (l i - c)*x^i) :=
      mul_le_mul (pow_le_pow_of_le_one hs.le hs' hk) he (by positivity) (by positivity)
    _ = (1-x) * ((y/x)^k * ∑ i ∈ range N, (l i - c)*x^i) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul (sub_le_sub_left hyx 1) ht (mul_nonneg (by positivity) hn)
      (sub_nonneg.mpr (hyx.trans hx.le))

end MirrorPeriods.Moments
