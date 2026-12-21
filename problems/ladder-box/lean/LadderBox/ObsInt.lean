import LadderBox.Observables
import LadderBox.Boundary

/-! # Domination and Fubini for the three one-gap observables -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set

private theorem quarter_sq {u : ℝ} (hu : 0 < u) :
    (u ^ (1/4:ℝ)) ^ 2 = u ^ (1/2:ℝ) := by
  rw [← rpow_mul_natCast hu.le]
  norm_num

private theorem log_quarter {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    log (1 + s*r) ≤ 4 * s ^ (1/4:ℝ) * r ^ (1/4:ℝ) := by
  have h := log_one_add_le_rpow (mul_pos hs hr).le (show (0:ℝ) < 1/4 by norm_num)
    (by norm_num)
  rw [mul_rpow hs.le hr.le] at h
  exact h.trans_eq (by ring)

private theorem gap_quarter {s : ℝ} (hs : 0 < s) :
    s ^ (-3/4:ℝ) * s = s ^ (1/4:ℝ) := by
  rw [← rpow_add_one hs.ne']
  norm_num

private theorem bound_score {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (c : ℝ) :
    |c * log (1 + s * r)| / s ≤ s ^ (-3/4:ℝ) * (c ^ 2 + 4*r^(1/2:ℝ)) := by
  rw [div_le_iff₀ hs, abs_mul, abs_of_nonneg (log_nonneg (le_add_of_nonneg_right (mul_pos hs hr).le)),
    mul_right_comm, gap_quarter hs]
  refine (mul_le_mul_of_nonneg_left (log_quarter hr hs) (abs_nonneg c)).trans ?_
  rw [← quarter_sq hr]
  have hm : |c| * 4 * r^(1/4:ℝ) ≤ c^2 + 4*(r^(1/4:ℝ))^2 := by
    nlinarith [sq_nonneg (|c| - 2*r^(1/4:ℝ)), sq_abs c]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hm (rpow_nonneg hs.le _))

private theorem bound_square {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs' : s ≤ 1) :
    |log (1 + s * r)^2| / s ≤ s ^ (-3/4:ℝ) * (16*r^(1/2:ℝ)) := by
  rw [div_le_iff₀ hs, abs_of_nonneg (sq_nonneg _), mul_right_comm, gap_quarter hs]
  have hl := log_nonneg (le_add_of_nonneg_right (mul_pos hs hr).le)
  refine (pow_le_pow_left₀ hl (log_quarter hr hs) 2).trans ?_
  rw [mul_pow, mul_pow, quarter_sq hs, quarter_sq hr, mul_assoc]
  have hm := rpow_le_rpow_of_exponent_ge hs hs' (show (1/4:ℝ) ≤ 1/2 by norm_num)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hm (by positivity))

private def rho (x : ℝ) (u : ℝ × ℝ) := x * u.1 / u.2

private theorem rho_integrable {x : ℝ} (hx : 0 < x) :
    Integrable (fun u => weight u * rho x u ^ (1/2:ℝ)) rays := by
  have h := ((gammaFactor_integrable (a := 1/2) (by norm_num)).mul_prod
    (gammaFactor_integrable (a := -(1/2)) (by norm_num))).const_mul (x ^ (1/2:ℝ))
  refine h.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioi), Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioi)] with u hu hv
  have hu' : 0 < u.1 := hu
  have hv' : 0 < u.2 := hv
  simp only [rho, weight, gammaFactor, div_rpow (mul_pos hx hu').le hv'.le,
    mul_rpow hx.le hu'.le, rpow_neg hv'.le]
  ring

private theorem unitPower : Integrable (fun s => s ^ (-3/4:ℝ)) unit :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)

theorem ae_pos : ∀ᵐ u ∂rays, 0 < u.1 ∧ 0 < u.2 :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioi)).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioi))

private theorem ae_prod_pos : ∀ᵐ p ∂unit.prod rays,
    p.1 ∈ Ioo (0:ℝ) 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioo)).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually ae_pos)


private theorem joint_centered {x : ℝ} (hx : 0 < x) (c : ℝ × ℝ → ℝ) (hm : Measurable c)
    (hc : Integrable (fun u => weight u * c u ^ 2) rays) :
    Integrable (fun p : ℝ × ℝ × ℝ =>
      weight p.2 * (c p.2 * ell (x*p.1) p.2) / p.1) (unit.prod rays) := by
  have ho := unitPower.mul_prod (hc.add ((rho_integrable hx).const_mul 4))
  refine ho.mono' (show Measurable (fun p : ℝ × ℝ × ℝ =>
    weight p.2 * (c p.2 * ell (x*p.1) p.2) / p.1) by unfold weight ell; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_prod_pos] with p hp
  have hρ : 0 < rho x p.2 := div_pos (mul_pos hx hp.2.1) hp.2.2
  have hw : 0 < weight p.2 := mul_pos (exp_pos _) (exp_pos _)
  have ha : x * p.1 * p.2.1 / p.2.2 = p.1 * rho x p.2 := by unfold rho; ring
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_div, abs_mul (weight p.2), abs_of_pos hw,
    abs_of_pos hp.1.1, ell, ha]
  rw [mul_div_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (bound_score hρ hp.1.1 (c p.2)) hw.le) (by
    apply le_of_eq
    ring)

variable {x : ℝ}

theorem jointA (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ × ℝ =>
      weight p.2 * (centered p.2.1 * ell (x*p.1) p.2) / p.1) (unit.prod rays) := by
  refine joint_centered hx (fun p => centered p.1) (by unfold centered; fun_prop) ?_
  refine ((Ratio.score_pow_integrable 2).mul_prod (integrableOn_exp_neg_Ioi 0).integrable).congr ?_
  exact Filter.Eventually.of_forall fun _ => by unfold weight centered; ring

theorem jointB (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ × ℝ =>
      weight p.2 * (centered p.2.2 * ell (x*p.1) p.2) / p.1) (unit.prod rays) := by
  refine joint_centered hx (fun p => centered p.2) (by unfold centered; fun_prop) ?_
  refine ((integrableOn_exp_neg_Ioi 0).integrable.mul_prod (Ratio.score_pow_integrable 2)).congr ?_
  exact Filter.Eventually.of_forall fun _ => by unfold weight centered; ring


theorem jointK (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ × ℝ =>
      weight p.2 * ell (x*p.1) p.2 ^ 2 / p.1) (unit.prod rays) := by
  have ho := unitPower.mul_prod ((rho_integrable hx).const_mul 16)
  refine ho.mono' (show Measurable (fun p : ℝ × ℝ × ℝ =>
    weight p.2 * ell (x*p.1) p.2 ^ 2 / p.1) by unfold weight ell; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_prod_pos] with p hp
  have hρ : 0 < rho x p.2 := div_pos (mul_pos hx hp.2.1) hp.2.2
  have hw : 0 < weight p.2 := mul_pos (exp_pos _) (exp_pos _)
  have ha : x * p.1 * p.2.1 / p.2.2 = p.1 * rho x p.2 := by unfold rho; ring
  simp only [Real.norm_eq_abs, abs_div, abs_mul (weight p.2), abs_of_pos hw,
    abs_of_pos hp.1.1, ell, ha]
  rw [mul_div_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (bound_square hρ hp.1.1 hp.1.2.le) hw.le) (by
    apply le_of_eq
    ring)

theorem integralA (hx : 0 < x) : Integrable (fun s => obsA (x*s) / s) unit := by
  simpa only [obsA, integral_div] using (jointA hx).integral_prod_left

theorem integralB (hx : 0 < x) : Integrable (fun s => obsB (x*s) / s) unit := by
  simpa only [obsB, integral_div] using (jointB hx).integral_prod_left

theorem integralK (hx : 0 < x) : Integrable (fun s => obsK (x*s) / s) unit := by
  simpa only [obsK, integral_div] using (jointK hx).integral_prod_left

end LadderBox.Obs
end
