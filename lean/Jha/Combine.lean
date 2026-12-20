import Jha.Regular
import Mathlib.NumberTheory.ZetaValues

/-! Differentiate the finite-difference identity and evaluate the initial column. -/
namespace Jha
open Filter Topology

theorem assemble (hg : ∀ n, deriv (G n) 1 = (T n : ℂ) / 6)
    (h : HasSum (fun n => deriv (G n) 1) ((-6 : ℂ) * (Real.pi ^ 4 / 90))) :
    HasSum T (-2 * Real.pi^4 / 5) := by
  apply Complex.hasSum_ofReal.mp
  convert h.mul_left (6 : ℂ) using 1
  · exact funext fun n => by rw [hg]; ring
  · push_cast
    ring

theorem first_deriv (w : ℂ) (hw : w ≠ 0) :
    deriv (F 0) w = -6 * (1 / w^4) := by
  have h := (((hasDerivAt_id' w).const_mul 2).add_const ((0:ℕ):ℂ)).mul
    ((hasDerivAt_const w (1:ℂ)).div ((hasDerivAt_id' w).pow 4) (pow_ne_zero 4 hw))
  exact h.deriv.trans (by simp; field_simp; ring)

theorem first_sum :
    HasSum (fun k : ℕ => deriv (F 0) ((k:ℂ)+1)) ((-6 : ℂ) * (Real.pi ^ 4 / 90)) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have h' := (Complex.hasSum_ofReal.mpr h).mul_left (-6 : ℂ)
  simpa [first_deriv, show ∀ k : ℕ, (k : ℂ) + 1 ≠ 0 from
    fun k => ne_of_apply_ne Complex.re (by simp; positivity)] using h'

theorem diff_pair
    (h : ∀ n w, 0 < Complex.re w → G n (w+1) - G n w = F (n+1) w - F n w)
    (n : ℕ) (w : ℂ) (hw : 0 < w.re) :
    deriv (G n) (w+1) - deriv (G n) w =
    deriv (F (n+1)) w - deriv (F n) w := by
  have he : (fun z => G n (z+1) - G n z) =ᶠ[𝓝 w] (fun z => F (n+1) z - F n z) :=
    (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hw)).mono (fun z hz => h n z hz)
  have hd := ((G_diff n (w+1) (by simp; positivity)).hasDerivAt.comp w
    ((hasDerivAt_id' w).add_const 1)).sub (G_diff n w hw).hasDerivAt
  simpa only [mul_one] using (he.hasDerivAt_iff.mp hd).unique
    ((F_diff (n+1) w hw).hasDerivAt.sub (F_diff n w hw).hasDerivAt)

private theorem strip (k : ℕ) (z : ℂ)
    (hz : z ∈ Metric.closedBall ((k:ℂ)+1) (1/2)) :
    ((k:ℝ)+1)/2 ≤ z.re := by
  have h := (Complex.re_le_norm ((k:ℂ)+1 - z)).trans
    (show ‖(k:ℂ)+1 - z‖ ≤ 1/2 by rw [← dist_eq_norm, dist_comm]; exact hz)
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem majorant (n k : ℕ) (u : ℝ) (hu : ((k:ℝ)+1)/2 ≤ u) :
    (2*u+n) * (8 * (1/2 : ℝ)^n / u^4) ≤
    128 * ((n:ℝ)+1) * (1/2 : ℝ)^n * (1/((k:ℝ)+1)^3) := by
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hn : 2*u+n ≤ 2*u*((n:ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ 2*u by linarith [Nat.cast_nonneg (α := ℝ) k])
      (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ (2*u*((n:ℝ)+1)) * (8 * (1/2 : ℝ)^n / u^4) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 16 * ((n:ℝ)+1) * (1/2 : ℝ)^n * (1 / u^3) := by field_simp; ring
    _ ≤ 16 * ((n:ℝ)+1) * (1/2 : ℝ)^n * (1 / (((k:ℝ)+1)/2)^3) := by gcongr
    _ = _ := by field_simp; ring

theorem F_bound
    (ub : ∀ n w, 0 < Complex.re w → ‖U n w‖ ≤ 8 * (1/2 : ℝ)^n / ‖w‖^4)
    (n k : ℕ) :
    ‖deriv (F n) ((k:ℂ)+1)‖ ≤ 256 * ((n:ℝ)+1) * (1/2 : ℝ)^n * (1/((k:ℝ)+1)^3) := by
  have hd : DifferentiableOn ℂ (F n) (Metric.closedBall ((k:ℂ)+1) (1/2)) :=
    fun z hz => (F_diff n z (lt_of_lt_of_le (by positivity) (strip k z hz))).differentiableWithinAt
  refine le_trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (C := 128 * ((n:ℝ)+1) * (1/2 : ℝ)^n * (1/((k:ℝ)+1)^3))
    (by norm_num) (hd.diffContOnCl_ball (Set.Subset.refl _)) ?_) (le_of_eq (by ring))
  intro z hz
  have h := strip k z (Metric.sphere_subset_closedBall hz)
  have ha : ‖2*z+n‖ ≤ 2 * ‖z‖ + n := by
    simpa [norm_mul] using norm_add_le (2*z) (n:ℂ)
  exact (norm_mul_le _ _).trans
    ((mul_le_mul ha (ub n z (lt_of_lt_of_le (by positivity) h))
      (norm_nonneg _) (by positivity)).trans (majorant n k _ (h.trans (Complex.re_le_norm z))))

end Jha
