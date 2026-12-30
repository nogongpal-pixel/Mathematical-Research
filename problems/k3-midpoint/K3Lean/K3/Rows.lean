import Mathlib.Basic.Real.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite row comparisons of K3-midpoint.tex §5. Throughout, `v` is fixed,
`P j` is the minimum in row `j`, and `a` denotes `t + |v|`. -/

open Set
noncomputable section

namespace K3.Rows

def cost (P : ℕ → ℝ) (h a : ℝ) (j : ℕ) : ℝ := P j - j * h * a

def threshold (P : ℕ → ℝ) (h : ℝ) (j : ℕ) : ℝ := (P (j+1) - P j) / h

variable {P : ℕ → ℝ} {h a : ℝ} {j N : ℕ}

/-- The threshold gap is precisely the interior row width from §5. -/
theorem threshold_gap (P : ℕ → ℝ) (h : ℝ) (j : ℕ) :
    threshold P h (j+1) - threshold P h j = (P (j+2) - 2*P (j+1) + P j) / h := by
  unfold threshold
  ring

theorem threshold_mono
    (hw : ∀ i, i+1 < N → 0 ≤ (P (i+2) - 2*P (i+1) + P i) / h) :
    MonotoneOn (threshold P h) (Iio N) := by
  refine monotoneOn_of_le_succ ordConnected_Iio fun i _ _ hi ↦ sub_nonneg.mp ?_
  exact (hw i hi).trans_eq (threshold_gap P h i).symm

private theorem up_iff (hh : 0 < h) :
    cost P h a j ≤ cost P h a (j+1) ↔ a ≤ threshold P h j := by
  rw [threshold, le_div_iff₀ hh, cost, cost, Nat.cast_add, Nat.cast_one]
  constructor <;> intro H <;> linarith only [H]

private theorem down_iff (hh : 0 < h) :
    cost P h a (j+1) ≤ cost P h a j ↔ threshold P h j ≤ a := by
  rw [threshold, div_le_iff₀ hh, cost, cost, Nat.cast_add, Nat.cast_one]
  constructor <;> intro H <;> linarith only [H]

/-- Among all rows of the finite patch `0,…,N`, it suffices to compare with
the previous and the next row. This includes ties and both end rows. -/
theorem row_min_iff (hh : 0 < h) (hj : j ≤ N)
    (hw : ∀ i, i+1 < N → 0 ≤ (P (i+2) - 2*P (i+1) + P i) / h) :
    (∀ k ≤ N, cost P h a j ≤ cost P h a k) ↔
      (0 < j → threshold P h (j-1) ≤ a) ∧ (j < N → a ≤ threshold P h j) := by
  refine ⟨fun hmin ↦ ⟨fun hjpos ↦ (down_iff hh).mp ?_, fun hjlt ↦
    (up_iff hh).mp (hmin _ hjlt)⟩, ?_⟩
  · simpa only [Nat.sub_add_cancel hjpos] using hmin (j-1) ((Nat.sub_le j 1).trans hj)
  rintro ⟨hlo, hhi⟩ k hk
  have hleft : AntitoneOn (cost P h a) (Iic j) := by
    refine antitoneOn_of_succ_le ordConnected_Iic fun i _ _ hi ↦ (down_iff hh).mpr ?_
    change i < j at hi
    exact (threshold_mono hw (show i < N by omega) (show j-1 < N by omega)
      (by omega)).trans (hlo (by omega))
  have hright : MonotoneOn (cost P h a) (Icc j N) := by
    refine monotoneOn_of_le_succ ordConnected_Icc fun i _ hi hs ↦ (up_iff hh).mpr ?_
    have hji : j < N := lt_of_le_of_lt hi.1 (show i < N from hs.2)
    exact (hhi hji).trans (threshold_mono hw hji (show i < N from hs.2) hi.1)
  exact (le_total k j).elim (fun hkj ↦ hleft hkj self_mem_Iic hkj)
    (fun hjk ↦ hright ⟨le_rfl, hj⟩ ⟨hjk, hk⟩ hjk)

/-- The interval of winning values of `a = t + |v|` for row `j+1`, with `t ≥ 0`. -/
theorem interior_interval {v : ℝ} (hh : 0 < h) (hj : j+1 < N)
    (hw : ∀ i, i+1 < N → 0 ≤ (P (i+2) - 2*P (i+1) + P i) / h)
    (hb : |v| ≤ threshold P h 0) :
    {a : ℝ | |v| ≤ a ∧ ∀ k ≤ N, cost P h a (j+1) ≤ cost P h a k} =
      Icc (threshold P h j) (threshold P h (j+1)) := by
  ext a
  simp only [mem_ofPred_eq, mem_Icc, row_min_iff hh hj.le hw, Nat.succ_pos, hj,
    true_implies, Nat.add_sub_cancel]
  exact ⟨And.right, fun ha ↦ ⟨hb.trans ((threshold_mono hw (show 0 < N by omega)
    (show j < N by omega) (Nat.zero_le j)).trans ha.1), ha⟩⟩

/-- At the seam the lower bound is exactly `|v|`. -/
theorem boundary_interval (v : ℝ) (hh : 0 < h) (hN : 0 < N)
    (hw : ∀ i, i+1 < N → 0 ≤ (P (i+2) - 2*P (i+1) + P i) / h) :
    {a : ℝ | |v| ≤ a ∧ ∀ k ≤ N, cost P h a 0 ≤ cost P h a k} =
      Icc |v| (threshold P h 0) := by
  ext a
  simp [row_min_iff hh hN.le hw, hN]

/-- Positivity criterion from (7) and (11). The error budgets `E` and `D` bound
the discrete Laplacian residual and the row minimum error respectively. -/
theorem interior_pos {P₀ Pp Pm W₀ Wp Wm E D M : ℝ} (hh : 0 < h)
    (hΔ : |(Wp - 2*W₀ + Wm) / h^2 - M| ≤ E)
    (h₀ : P₀ - W₀ ≤ D) (hp : 0 ≤ Pp - Wp) (hm : 0 ≤ Pm - Wm)
    (hbudget : E*h^2 + 2*D < M*h^2) : 0 < (Pp - 2*P₀ + Pm) / h := by
  have hw := (le_div_iff₀ (pow_pos hh 2)).mp (le_sub_iff_add_le.mp (abs_le.mp hΔ).1)
  exact div_pos (by linarith only [hw, h₀, hp, hm, hbudget]) hh

/-- The same criterion also gives a strict gap between `|v|` and the first switch. -/
theorem boundary_pos {P₀ Pp W₀ Wp E D M v : ℝ} (hh : 0 < h)
    (hΔ : |2*(Wp - W₀) / h^2 - M - 2*|v|/h| ≤ E)
    (h₀ : P₀ - W₀ ≤ D) (hp : 0 ≤ Pp - Wp)
    (hbudget : E*h^2 + 2*D < M*h^2) : |v| < (Pp - P₀) / h := by
  have hw := (le_div_iff₀ (pow_pos hh 2)).mp
    (le_sub_iff_add_le.mp (le_sub_iff_add_le.mp (abs_le.mp hΔ).1))
  rw [add_mul, add_mul, sq, ← mul_assoc (2 * |v| / h), div_mul_cancel₀ _ hh.ne'] at hw
  exact (lt_div_iff₀ hh).mpr (by linarith only [hw, h₀, hp, hbudget])

end K3.Rows
