module

public import MirrorPeriods.SunsetExtra.Normalized

/-!
# A quantitative wedge of analytic continuation for the inverse
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Set Metric Real

variable {n : ℕ} {z : ℂ}

private theorem norm_tangent (hn : 4 ≤ n) (hz : z ∈ cap) (hne : z ≠ 1)
    (x : Angles n) (hx : scaled x < 1) :
    let b := 1 + (reciprocalMean n - 1) * ‖z-1‖
    log ‖1 + threshold n * z * (height x : ℂ)‖ - log (1-scaled x) ≤
      log b + ‖z-1‖ / b * (reciprocal x - reciprocalMean n) := by
  intro b
  have h₀ : 0 < 1-scaled x := sub_pos.mpr hx
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr (reciprocal_ge hn)) (norm_nonneg _))
  have hp := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (slit_height hn (threshold_slit hn hz hne) x))
  have hl := log_le_sub_one_of_pos (div_pos (div_pos hp h₀) hb)
  rw [log_div (div_pos hp h₀).ne' hb.ne', log_div hp.ne' h₀.ne'] at hl
  refine sub_le_iff_le_add'.mp (hl.trans ?_)
  have hu : ‖1 + threshold n * z * (height x:ℂ)‖ ≤ 1-scaled x + ‖z-1‖ * scaled x := by
    rw [normalized_height hn,show 1-z*(scaled x:ℂ) = (1-scaled x)+(1-z)*(scaled x:ℂ) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_sub_rev (1:ℂ) z,Complex.norm_of_nonneg (scaled_nn x),← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_of_nonneg h₀.le]
  unfold reciprocal
  field_simp
  unfold b
  linarith only [hu]

theorem normal_growth (hn : 4 ≤ n) (hz : z ∈ cap) (hne : z ≠ 1) :
    ‖z‖ ≤ ‖normal n z‖ * (1+(reciprocalMean n-1)*‖z-1‖) := by
  have hs := threshold_slit hn hz hne
  let b := 1 + (reciprocalMean n - 1) * ‖z-1‖
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr (reciprocal_ge hn)) (norm_nonneg _))
  have ht : Integrable (fun x => ‖z-1‖ / b * (reciprocal x - reciprocalMean n)) (torus n) :=
    ((reciprocal_integrable hn).sub (integrable_const _)).const_mul _
  have hi : Integrable (fun x => log ‖1 + threshold n * z * (height x : ℂ)‖) (torus n) :=
    by simpa only [RCLike.re_to_complex,Complex.log_re] using
      (int_torus (cont_logTerm hn hs)).re
  have h : (sourceLog n 1 - sourceLog n z).re ≤ log b := by
    rw [sourceLog,sourceLog,mul_one,neg_sub_neg,Complex.sub_re,logAverage_re hn hs,
      logAverage_threshold hn,Complex.ofReal_re,← integral_sub hi (threshold_log_integrable hn)]
    refine le_trans (integral_mono_ae (hi.sub (threshold_log_integrable hn))
      ((integrable_const (log b)).add ht) ?_) ?_
    · exact (scaled_lt_ae hn).mono fun x hx => norm_tangent hn hz hne x hx
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ht,integral_const_mul,
      integral_sub (reciprocal_integrable hn) (integrable_const _),← reciprocalMean]
    simp
  have h₁ := Real.exp_le_exp.mpr h
  rw [Real.exp_log hb,← neg_sub,Complex.neg_re,Real.exp_neg] at h₁
  rw [normal_formula hn,norm_mul,Complex.norm_exp,mul_assoc]
  apply le_mul_of_one_le_right (norm_nonneg _)
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp h₁

/-- In the target wedge, all preimages in the enclosure lie in its interior. -/
structure WedgeRegular (n : ℕ) (c : ℝ) : Prop where
  pos : 0 < c
  small : c ≤ 1/2
  inside : ∀ z ∈ cap, normal n z ∈ wedge c → z ∈ wedge (99/100)

theorem cap_dist (hz : z ∈ cap) : ‖z-1‖ ≤ 200 := by
  have h := norm_sub_le z (1:ℂ)
  rw [norm_one] at h
  change ‖z‖ ≤ 1+99/100*‖z-1‖ at hz
  linarith

theorem regular_wedge_exists (hn : 4 ≤ n) :
    ∃ c, WedgeRegular n c := by
  obtain ⟨C,hC,h⟩ := normal_upper hn
  let c := 1 / (50000*(1+C))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/2 := by unfold c; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨c,hc,hc',?_⟩
  intro z hz hw
  have hne : z ≠ 1 := by rintro rfl; rw [normal_one hn] at hw; exact one_off_wedge _ hw
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h₁ : ‖normal n z‖ < 1 + ‖z-1‖ / 50000 := by
    apply lt_of_lt_of_le hw
    apply add_le_add le_rfl
    apply le_trans (mul_le_mul_of_nonneg_left (h z hz) hc.le)
    unfold c
    field_simp
    linarith
  have h₂ : 1+(reciprocalMean n-1)*‖z-1‖ ≤ 201 := by
    linarith only [cap_dist hz,mul_le_mul_of_nonneg_right (reciprocal_bound hn) hp.le,hp]
  apply (normal_growth hn hz hne).trans_lt
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right h₁ (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr (reciprocal_ge hn)) hp.le)))
  linarith only [mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_le_mul_of_nonneg_right (reciprocal_bound hn) hp.le,hp]

end MirrorPeriods.Sunset
