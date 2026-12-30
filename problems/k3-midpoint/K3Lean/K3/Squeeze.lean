import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! Derivatives of a function sandwiched between its endpoint support lines.
Continuity of the slopes is only needed at the point of differentiation. -/
open Filter Set
open scoped Topology

namespace K3.Squeeze

variable {f d : ℝ → ℝ} {I : Set ℝ} {x : ℝ}

/-- The estimate for the absolute remainder is independent of the direction
in which the second point approaches the first. -/
theorem from_bounds (hc : ContinuousWithinAt d I x)
    (hb : ∀ y ∈ I, d x * (y-x) ≤ f y - f x ∧ f y - f x ≤ d y * (y-x)) :
    HasDerivWithinAt f (d x) I x := by
  have hd : Tendsto (fun y => |d y - d x|) (𝓝[I] x) (𝓝 0) := by
    simpa using (hc.tendsto.sub (tendsto_const_nhds (x := d x))).abs
  rw [hasDerivWithinAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (.of_forall fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨hl,hu⟩ := hb y hy
  simp only [Real.norm_eq_abs, smul_eq_mul]
  by_cases he : y = x
  · simp [he]
  have hdxy := abs_ne_zero.mpr (sub_ne_zero.mpr he)
  have hr : |f y - f x - (y-x) * d x| ≤ |y-x| * |d y - d x| := by
    rw [abs_of_nonneg (show 0 ≤ f y - f x - (y-x)*d x by linarith only [hl]), ← abs_mul]
    exact le_trans (by linarith only [hu]) (le_abs_self _)
  exact (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (abs_nonneg _))).trans_eq
    (inv_mul_cancel_left₀ hdxy _)

/-- Reversing the supporting inequalities gives the concave version. -/
theorem from_reverse (hc : ContinuousWithinAt d I x)
    (hb : ∀ y ∈ I, d y * (y-x) ≤ f y - f x ∧ f y - f x ≤ d x * (y-x)) :
    HasDerivWithinAt f (d x) I x := by
  have h : HasDerivWithinAt (fun y => -f y) (-(d x)) I x := by
    apply from_bounds (d := fun y => -d y) hc.neg
    intro y hy
    obtain ⟨hl,hu⟩ := hb y hy
    constructor <;> linarith only [hl,hu]
  simpa [Pi.neg_def] using h.neg

variable {a b m t : ℝ}

theorem of_right (ht : 0 < t) (h : HasDerivWithinAt f m (Icc 0 t) 0) :
    HasDerivWithinAt f m (Ici 0) 0 :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht)

theorem of_inside (hx : x ∈ Ioo a b) (h : HasDerivWithinAt f m (Icc a b) x) :
    HasDerivAt f m x :=
  h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

end K3.Squeeze

