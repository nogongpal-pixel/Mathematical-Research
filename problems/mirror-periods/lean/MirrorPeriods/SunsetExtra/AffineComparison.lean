module

public import MirrorPeriods.SunsetExtra.JetInverse

/-!
# Replacing the inverse in the error by its affine approximation
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Metric
variable {n : ℕ} {c : ℝ} {v : ℂ}

theorem affinePreimage_analytic (n : ℕ) (v : ℂ) : AnalyticAt ℂ (affinePreimage n) v := by
  exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).div_const)

theorem affinePreimage_dist (hn : 4 ≤ n) (v : ℂ) :
    ‖affinePreimage n v - 1‖ = ‖v-1‖ / reciprocalMean n := by
  rw [affinePreimage,add_sub_cancel_left,norm_div,Complex.norm_of_nonneg (mean_pos hn).le]

theorem affinePreimage_le (hn : 4 ≤ n) (v : ℂ) :
    ‖affinePreimage n v - 1‖ ≤ ‖v-1‖ := by
  rw [affinePreimage_dist hn]
  exact div_le_self (norm_nonneg _) (reciprocal_ge hn)

theorem affinePreimage_wedge (hn : 4 ≤ n) (hv : v ∈ wedge c) :
    affinePreimage n v ∈ wedge c := by
  have hm := mean_ne hn
  have he : (reciprocalMean n:ℂ) * affinePreimage n v =
      ((reciprocalMean n-1:ℝ):ℂ) + v := by
    rw [affinePreimage,mul_add,mul_div_cancel₀ _ hm]
    push_cast
    ring
  have h := norm_add_le ((reciprocalMean n-1:ℝ):ℂ) v
  rw [← he,norm_mul,Complex.norm_of_nonneg (mean_pos hn).le,
    Complex.norm_of_nonneg (sub_nonneg.mpr (reciprocal_ge hn))] at h
  change ‖affinePreimage n v‖ < 1+c*‖affinePreimage n v-1‖
  rw [affinePreimage_dist hn]
  apply lt_of_mul_lt_mul_left _ (mean_pos hn).le
  rw [mul_add,mul_one,mul_left_comm,mul_div_cancel₀ _ (mean_pos hn).ne']
  change ‖v‖ < 1+c*‖v-1‖ at hv
  linarith

theorem affinePreimage_ball (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    closedBall (affinePreimage n v) (1/10*‖affinePreimage n v - 1‖) ⊆ wedge (99/100) := by
  have h := affinePreimage_wedge hn hv
  exact wedge_absorb (a := c) (by norm_num) (by linarith only [hr.small]) (le_of_lt h) (wedge_ne h)

theorem inverse_in_collar (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    ∀ᶠ v in 𝓝[wedge c] (1:ℂ), normalInverse n v ∈
      closedBall (affinePreimage n v) (1/10*‖affinePreimage n v - 1‖) := by
  have h := (normalInverse_affine_diff hn hr).isLittleO (show (1:ℝ) < 1+1/4 by norm_num)
  have hp := mean_pos hn
  filter_upwards [h.def (show 0 < (1:ℝ)/10 / reciprocalMean n by positivity)] with v hv
  rw [mem_closedBall,dist_eq_norm,affinePreimage_dist hn]
  rw [rpow_one,Real.norm_of_nonneg (norm_nonneg _)] at hv
  exact hv.trans_eq (by ring)

private theorem inverseError_estimate (hn : 4 ≤ n) (hr : WedgeRegular n c)
    (hv : v ∈ wedge c)
    (hp : normalInverse n v ∈ closedBall (affinePreimage n v) (1/10*‖affinePreimage n v - 1‖)) :
    ‖inverseError n v - logTail n (affinePreimage n v)‖ ≤
      tailBound n * (2*‖v-1‖)^(beta n - 1) * ‖normalInverse n v - affinePreimage n v‖ := by
  let S := closedBall (affinePreimage n v) (1/10*‖affinePreimage n v - 1‖)
  have hs : S ⊆ wedge (99/100) := affinePreimage_ball hn hr hv
  have hc : S ⊆ cap := hs.trans (wedge_subset_cap le_rfl)
  have hd : ∀ u ∈ S, HasDerivWithinAt (logTail n) (tailSlope n u) S u :=
    fun u hu => (logTail_deriv hn u (hc hu) (wedge_ne (hs hu))).hasDerivWithinAt
  have h₀ : affinePreimage n v ∈ S := mem_closedBall_self (by positivity)
  apply (convex_closedBall _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd _ h₀ hp
  intro u hu
  apply (tailSlope_bound hn (hc hu) (wedge_ne (hs hu))).trans
  apply mul_le_mul_of_nonneg_left _ (tailBound_nn _)
  apply rpow_le_rpow (norm_nonneg _) _ (sub_nonneg.mpr (one_le_beta hn))
  exact (collar_upper (by norm_num) hu).trans (mul_le_mul_of_nonneg_left
    (affinePreimage_le hn _) (by norm_num))

theorem inverseError_affine (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => inverseError n v - logTail n (affinePreimage n v))
      (beta n + 1/4) := by
  obtain ⟨C,hC,hs⟩ := normalInverse_affine_diff hn hr
  have hB := tailBound_nn n
  refine ⟨tailBound n * 2^(beta n-1) * C,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,inverse_in_collar hn hr,hs] with v hv hp h
  apply (inverseError_estimate hn hr hv hp).trans
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [show beta n + 1/4 = beta n-1+(1+1/4) by ring,
    Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr (wedge_ne hv))) (beta n-1),
    Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact le_of_eq (by ring)

theorem affine_inverse_order (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => normalInverse n v - jetInverse hn v +
      (reciprocalMean n:ℂ)⁻¹ * logTail n (affinePreimage n v)) (beta n + 1/4) := by
  have h := (implicit_order hn hr).mono (show beta n + 1/4 ≤ beta n + 1 by linarith)
  apply (h.sub ((inverseError_affine hn hr).const_mul (reciprocalMean n:ℂ)⁻¹)).congr
  exact Eventually.of_forall fun v => by ring

theorem beta_transfer (n : ℕ) : alpha n < beta n + 1/4 := by
  unfold beta; linarith

end MirrorPeriods.Sunset
