import Jha.Regular
import Jha.Bound

/-! Vanishing of the derivative boundary term for fixed `n`. -/

namespace Jha
open Filter Topology Metric

/- The degree-four prefactor of `U`, divided by `w ^ 4` and written in `x = w⁻¹`. -/
private noncomputable def gRev (n : ℕ) (x : ℂ) : ℂ :=
  let t : ℂ := n + 1
  (-(1 - 2 * n * x - x) * ((205 * t^2 - 160 * t + 32) * (1 - x)^2 * (1 - x + 4 * t * x) +
    t^2 * (1145 * t^2 - 895 * t + 179) * (1 - x) * x^2 + t^3 * Q t * x^3)) / D n

private theorem G_eq_rev (n : ℕ) (w : ℂ) (hw : w ≠ 0) :
    G n w = gRev n w⁻¹ * (w^4 * U n w) := by
  dsimp only [G, gRev, P]
  field_simp

private theorem G_bound (n : ℕ) :
    ∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.re → ‖G n w‖ ≤ C := by
  have hc : Continuous (gRev n) := by
    unfold gRev
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C * (8 * (1 / 2 : ℝ)^n), fun w hw => ?_⟩
  have hw' := hw.trans (Complex.re_le_norm w)
  have hrev : ‖gRev n w⁻¹‖ ≤ C := hC _ (by
    simpa [mem_closedBall, norm_inv] using inv_le_one_of_one_le₀ hw')
  rw [G_eq_rev n w (norm_pos_iff.mp (zero_lt_one.trans_le hw')), norm_mul]
  refine mul_le_mul hrev ?_ (norm_nonneg _) ((norm_nonneg _).trans hrev)
  rw [norm_mul, norm_pow, mul_comm, ← le_div_iff₀ (pow_pos (zero_lt_one.trans_le hw') 4)]
  exact U_bound n w (zero_lt_one.trans_le hw)

/-- Cauchy's estimate on the disk of radius `k` centered at `k + 1` gives a bound `C / k`. -/
theorem G_top (n : ℕ) :
    Tendsto (fun k : ℕ => deriv (G n) ((k : ℂ) + 1)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := G_bound n
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hball : ∀ w ∈ closedBall ((k : ℂ) + 1) (k : ℝ), 1 ≤ w.re := by
    intro w hw
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
    simpa [sub_le_iff_le_add] using (Complex.re_le_norm _).trans hw
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (Nat.cast_pos.mpr hk)
    (DifferentiableOn.diffContOnCl_ball ?_ Set.Subset.rfl) fun w hw =>
      hC w (hball w (sphere_subset_closedBall hw))
  exact fun w hw => (G_diff n w (zero_lt_one.trans_le (hball w hw))).differentiableWithinAt

end Jha
