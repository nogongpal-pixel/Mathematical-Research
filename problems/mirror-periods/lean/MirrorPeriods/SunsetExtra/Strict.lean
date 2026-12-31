module

public import MirrorPeriods.SunsetExtra.Boundary

/-!
# A uniform enclosure of the inverse image of the disk
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {y : ℂ}

private theorem scalar_tangent {d X u : ℝ} (hX : X < 1) (hd : 0 < d)
    (hu : u ≤ (1 - X) + d * X) (hp : 0 < u) :
    let b := 1 + 99/100 * d
    Real.log u - Real.log (1-X) ≤
      Real.log b + d / b * ((1-X)⁻¹ - 199/100) := by
  intro b
  have h : 0 < 1-X := sub_pos.mpr hX
  have hb : 0 < b := by unfold b; positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos (div_pos hp h) hb)
  rw [Real.log_div (div_pos hp h).ne' hb.ne',Real.log_div hp.ne' h.ne'] at h₁
  refine sub_le_iff_le_add'.mp (h₁.trans ?_)
  field_simp
  unfold b
  linarith only [hu]

private theorem pointwise_bound (hn : 4 ≤ n) (y : ℂ) (x : Angles n) :
    ‖1 + y * (height x : ℂ)‖ ≤ (1 - scaled x) + ‖1 + y * (mass n : ℂ)‖ * scaled x := by
  rw [height_split hn]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_of_nonneg (scaled_nn x),← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr (scaled_le x))]

theorem logAverage_re (hn : 4 ≤ n) (hy : y ∈ slit n) :
    (logAverage n y).re = ∫ x, Real.log ‖1 + y * (height x : ℂ)‖ ∂torus n := by
  simpa only [logAverage,RCLike.re_to_complex,Complex.log_re] using
    (integral_re (int_torus (cont_logTerm hn hy))).symm

private theorem tangent_estimate (hn : 4 ≤ n) (hy : y ∈ slit n) :
    (logAverage n y).re - ∫ x, Real.log (1 - scaled x) ∂torus n <
      Real.log (1 + 99/100 * ‖1 + y * (mass n : ℂ)‖) := by
  let d := ‖1 + y * (mass n : ℂ)‖
  let b := 1 + 99/100 * d
  have hd : 0 < d := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hy)
  have hb : 0 < b := by unfold b; positivity
  have ht : Integrable (fun x => d / b * (reciprocal x - 199/100)) (torus n) :=
    ((reciprocal_integrable hn).sub (integrable_const _)).const_mul _
  have hi : Integrable (fun x => Real.log ‖1 + y * (height x : ℂ)‖) (torus n) :=
    by simpa only [RCLike.re_to_complex,Complex.log_re] using
      (int_torus (cont_logTerm hn hy)).re
  rw [logAverage_re hn hy, ← integral_sub hi (threshold_log_integrable hn)]
  refine lt_of_le_of_lt (integral_mono_ae (hi.sub (threshold_log_integrable hn))
    ((integrable_const (Real.log b)).add ht) ?_) ?_
  · filter_upwards [scaled_lt_ae hn] with x hx
    exact scalar_tangent hx hd (pointwise_bound hn _ _)
      (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (slit_height hn hy x)))
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ht,integral_const_mul,
    integral_sub (reciprocal_integrable hn) (integrable_const _),← reciprocalMean]
  simp only [integral_const, probReal_univ, one_smul]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (div_pos hd hb)
    (sub_neg.mpr ((reciprocal_bound hn).trans_lt (by norm_num))))

theorem rho_eq (hn : 4 ≤ n) :
    rho n = (mass n)⁻¹ * Real.exp (-(∫ x, Real.log (1 - scaled x) ∂torus n)) := by
  rw [threshold_log_value hn,neg_sub,Real.exp_sub,Real.exp_log (mass_pos hn),rho,
    Real.exp_neg,← mul_div_assoc,inv_mul_cancel₀ (mass_pos hn).ne',one_div]
  rfl

theorem mirror_norm (n : ℕ) (y : ℂ) :
    ‖mirror n y‖ = ‖y‖ * Real.exp (-(logAverage n y).re) := by
  simp only [mirror,norm_mul,Complex.norm_exp,Complex.neg_re]

theorem strict_bound (hn : 4 ≤ n) (hy : y ∈ slit n) (hm : ‖mirror n y‖ ≤ rho n) :
    ‖y * (mass n : ℂ)‖ < 1 + 99/100 * ‖1 + y * (mass n : ℂ)‖ := by
  have h := Real.exp_lt_exp.mpr (tangent_estimate hn hy)
  rw [Real.exp_log (by positivity),sub_eq_add_neg,Real.exp_add] at h
  rw [mirror_norm,rho_eq hn,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at hm
  rw [norm_mul,Complex.norm_of_nonneg (mass_pos hn).le,mul_comm]
  apply lt_of_le_of_lt _ h
  rw [← le_div_iff₀' (mass_pos hn),div_eq_inv_mul]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hm

theorem shield_interior (hn : 4 ≤ n) (hy : y ∈ slit n) (hm : ‖mirror n y‖ ≤ rho n) :
    y ∈ interior (shield n) := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_lt (f := fun z : ℂ => ‖z * (mass n : ℂ)‖)
      (g := fun z => 1 + 99/100 * ‖1 + z * (mass n : ℂ)‖) (by fun_prop) (by fun_prop)).mem_nhds
        (strict_bound hn hy hm)) ?_)
  exact fun _ h => le_of_lt h

theorem slit_of_norm (hn : 4 ≤ n) (hy : ‖y‖ < (mass n)⁻¹) : y ∈ slit n := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_mul,Complex.norm_of_nonneg (mass_pos hn).le,← lt_div_iff₀ (mass_pos hn),one_div]
  exact hy

theorem mirror_norm_lt (hn : 4 ≤ n) (hy : ‖y‖ < (mass n)⁻¹) : ‖mirror n y‖ < rho n := by
  have hs := slit_of_norm hn hy
  rw [mirror_norm,rho_eq hn]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hy (Real.exp_pos _))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mass_pos hn).le)
  rw [Real.exp_le_exp,neg_le_neg_iff,logAverage_re hn hs]
  have hi : Integrable (fun x => Real.log ‖1 + y * (height x : ℂ)‖) (torus n) := by
    simpa only [RCLike.re_to_complex,Complex.log_re] using (int_torus (cont_logTerm hn hs)).re
  apply integral_mono_ae (threshold_log_integrable hn) hi
  filter_upwards [scaled_lt_ae hn] with x hx
  apply Real.log_le_log (sub_pos.mpr hx)
  have h := norm_sub_norm_le (1:ℂ) (-(y * (height x : ℂ)))
  rw [norm_one,norm_neg,norm_mul,Complex.norm_of_nonneg (show 0 ≤ height x from sq_nonneg ‖walk x‖),
    sub_neg_eq_add] at h
  refine le_trans (sub_le_sub_left ?_ 1) h
  rw [scaled,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hy.le (sq_nonneg _)

end MirrorPeriods.Sunset
