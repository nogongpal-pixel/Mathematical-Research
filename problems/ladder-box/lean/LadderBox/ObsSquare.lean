import LadderBox.Observables
import LadderBox.Score

/-! # The second logarithmic moment of a sum of exponential variables -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set
open LadderBox.Ratio

private theorem centered_first_int :
    Integrable (fun v => exp (-v) * centered v) ray := by
  simpa only [pow_one, centered] using score_pow_integrable 1

private theorem centered_second_int :
    Integrable (fun v => exp (-v) * centered v ^ 2) ray :=
  score_pow_integrable 2

private theorem shifted_second (b : ℝ) :
    (∫ v, exp (-v) * (centered v + b) ^ 2 ∂ray) =
      Sector.zetaNat 2 + b ^ 2 := by
  have hx := centered_first_int.mul_const (2*b)
  have hy := ((integrableOn_exp_neg_Ioi 0).integrable.mul_const (b^2))
  have e (v : ℝ) : exp (-v) * (centered v + b) ^ 2 =
      exp (-v) * centered v ^ 2 + exp (-v) * centered v * (2*b) + exp (-v) * b ^ 2 := by
    ring
  simp_rw [e]
  have hs : Integrable (fun v => exp (-v) * centered v ^ 2 + exp (-v) * centered v * (2*b)) ray :=
    centered_second_int.add hx
  rw [integral_add hs hy, integral_add centered_second_int hx, integral_mul_const,
    integral_mul_const]
  change (∫ v, exp (-v) * (log v + Real.eulerMascheroniConstant)^2 ∂ray) +
    (∫ v, exp (-v) * (log v + Real.eulerMascheroniConstant) ∂ray) * (2*b) +
    (∫ v in Ioi (0:ℝ), exp (-v)) * b^2 = _
  rw [score_second, score_first, integral_exp_neg_Ioi_zero, zero_mul, add_zero, one_mul]

private theorem scaled_second {t : ℝ} (ht : 0 < t) :
    (∫ v, exp (-v/t) * centered v ^ 2 ∂ray) = t * (Sector.zetaNat 2 + log t ^ 2) := by
  have h := integral_comp_mul_right_Ioi (fun v => exp (-v/t) * centered v ^ 2) 0 ht
  rw [zero_mul, smul_eq_mul] at h
  rw [ray, ← (mul_inv_cancel_left₀ ht.ne' (∫ v in Ioi (0:ℝ), exp (-v/t) * centered v ^ 2)),
    ← h, ← shifted_second]
  refine congrArg (t * ·) (setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_)
  have hv' : 0 < v := hv
  dsimp only
  rw [neg_div, mul_div_cancel_right₀ _ ht.ne', centered, centered, log_mul hv'.ne' ht.ne']
  ring

private theorem zeta₂_pos : 0 < Sector.zetaNat 2 :=
  (summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).tsum_pos (fun _ => by positivity)
    1 (by norm_num)

theorem density_square {t : ℝ} (ht : 0 < t) (hn : t ≠ 1) :
    Integrable (fun w => Score.density t w * centered w ^ 2) ray ∧
    (∫ w, Score.density t w * centered w ^ 2 ∂ray) =
      Sector.zetaNat 2 + log t * Scalar.f t := by
  have hp := zeta₂_pos
  have h : Integrable (fun v => exp (-v/t) * centered v ^ 2) ray :=
    .of_integral_ne_zero ((scaled_second ht).trans_ne (by positivity))
  have e (v : ℝ) : Score.density t v * centered v ^ 2 =
      (exp (-v) * centered v ^ 2 - exp (-v/t) * centered v ^ 2) / (1-t) := by
    rw [Score.density, div_mul_eq_mul_div, sub_mul]
  simp_rw [e]
  refine ⟨(centered_second_int.sub h).div_const _, ?_⟩
  rw [integral_div, integral_sub centered_second_int h, scaled_second ht, Scalar.f_eq ht,
    if_neg hn, show (∫ v, exp (-v) * centered v ^ 2 ∂ray) = Sector.zetaNat 2 from score_second]
  rw [← neg_sub t 1]
  field_simp [sub_ne_zero.mpr hn]
  ring

private theorem second_pair :
    Integrable (fun u => weight u * centered u.2 ^ 2) rays ∧
    (∫ u, weight u * centered u.2 ^ 2 ∂rays) = Sector.zetaNat 2 := by
  simp only [weight, mul_assoc]
  refine ⟨((integrableOn_exp_neg_Ioi 0).integrable.mul_prod centered_second_int), ?_⟩
  rw [rays, integral_prod_mul (fun v => exp (-v)) (fun w => exp (-w) * centered w ^ 2)]
  rw [show (∫ v, exp (-v) * centered v ^ 2 ∂ray) = Sector.zetaNat 2 from score_second,
    show (∫ v, exp (-v) ∂ray) = 1 from integral_exp_neg_Ioi_zero, one_mul]

private theorem ell_centered {t : ℝ} (ht : 0 < t) :
    ∀ᵐ u ∂rays, centered (u.2 + t*u.1) = centered u.2 + ell t u := by
  have h₁ : ∀ᵐ y ∂ray, 0 < y := ae_restrict_mem measurableSet_Ioi
  refine ((Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h₁).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually h₁)).mono fun u hu => ?_
  have hp := add_pos hu.2 (mul_pos ht hu.1)
  have e : 1 + t * u.1 / u.2 = (u.2 + t * u.1) / u.2 := by
    rw [add_div, div_self hu.2.ne']
  rw [centered, centered, ell, e, log_div hp.ne' hu.2.ne']
  ring

theorem square_pair {t : ℝ} (ht : 0 < t)
    (h : Integrable (fun u => weight u * centered (u.2 + t*u.1) ^ 2) rays ∧
      (∫ u, weight u * centered (u.2 + t*u.1) ^ 2 ∂rays) =
        Sector.zetaNat 2 + log t * Scalar.f t) :
    obsK t + 2 * obsB t = log t * Scalar.f t := by
  have he := ell_centered ht
  have hk : Integrable (fun u => weight u * (ell t u ^ 2)) rays := by
    refine ((h.1.add second_pair.1).const_mul 2).mono'
      (show Measurable (fun u => weight u * (ell t u ^ 2)) by
        unfold ell weight; fun_prop).aestronglyMeasurable ?_
    refine he.mono fun u hu => ?_
    have hp : 0 ≤ weight u := mul_nonneg (exp_pos _).le (exp_pos _).le
    simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _)), hu]
    have hq := mul_nonneg hp (sq_nonneg (2 * centered u.2 + ell t u))
    nlinarith only [hq]
  have hb : Integrable (fun u => weight u * (centered u.2 * ell t u)) rays := by
    refine (((h.1.sub second_pair.1).sub hk).div_const 2).congr (he.mono fun u hu => ?_)
    simp only [Pi.sub_apply, hu]
    ring
  rw [obsK, obsB, ← integral_const_mul, ← integral_add hk (hb.const_mul 2)]
  have hv : (∫ u, weight u * (ell t u ^ 2) + 2 * (weight u * (centered u.2 * ell t u)) ∂rays) =
      ∫ u, weight u * centered (u.2 + t*u.1) ^ 2 - weight u * centered u.2 ^ 2 ∂rays := by
    refine integral_congr_ae (he.mono fun u hu => ?_)
    simp only [hu]
    ring
  rw [hv, integral_sub h.1 second_pair.1, h.2, second_pair.2, add_sub_cancel_left]


/-- The isolated parameter value xs = 1 has measure zero. No formula
for the density at that value is needed. -/
theorem square_from_moments {x : ℝ} (hx : 0 < x)
    (hk : Integrable (fun s => obsK (x*s) / s) unit)
    (hb : Integrable (fun s => obsB (x*s) / s) unit)
    (h : ∀ t : ℝ, 0 < t → t ≠ 1 → obsK t + 2*obsB t = log t * Scalar.f t) :
    K x + 2*B x = ∫ s, log (x*s)*Scalar.f (x*s)/s ∂unit := by
  have he : ∀ᵐ s : ℝ ∂unit, s ≠ 1/x :=
    ae_restrict_of_ae (show ∀ᵐ s : ℝ ∂volume, s ≠ 1/x by simp [ae_iff])
  rw [K, B, ← integral_const_mul, ← integral_add hk (hb.const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with s hs hs'
  have ht : x*s ≠ 1 := fun hc => hs ((eq_div_iff hx.ne').mpr ((mul_comm s x).trans hc))
  rw [← h _ (mul_pos hx hs'.1) ht, add_div, mul_div_assoc]

end LadderBox.Obs
end
