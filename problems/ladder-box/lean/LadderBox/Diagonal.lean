import LadderBox.ObsInt
import LadderBox.Convolution
import LadderBox.ScoreTest

/-! # The logarithmic score and the convolution increment -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set
open LadderBox.Ratio

private theorem exp_first_int : Integrable (fun v => v * exp (-v)) ray := by
  have h : (∫ v, v * exp (-v) ∂ray) = 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, ray] using
      integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num)
  exact .of_integral_ne_zero (h.trans_ne one_ne_zero)

private theorem ln_aff_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun v => exp (-v) * log (a+b*v)) ray := by
  have h := ((integrableOn_exp_neg_Ioi 0).integrable.const_mul (‖log a‖+a)).add
    (exp_first_int.const_mul b)
  refine h.mono'
    (show Measurable (fun v => exp (-v) * log (a+b*v)) by fun_prop).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_
  have hp := mul_pos hb (show 0 < v from hv)
  have hu := log_le_sub_one_of_pos (add_pos ha hp)
  have hl := log_le_log ha (le_add_of_nonneg_right hp.le)
  have hn : ‖log (a+b*v)‖ ≤ ‖log a‖+a+b*v := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_le_abs (log a), abs_nonneg (log a)]
  simp only [Pi.add_apply, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left hn (exp_pos (-v)).le).trans_eq (by ring)

private theorem density_g {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : Measurable g) (hi : Integrable (fun v => exp (-v) * g v) ray) :
    Integrable (fun v => Score.density t v * g v) ray := by
  refine (hi.norm.div_const (1-t)).mono'
    (show Measurable (fun v => Score.density t v * g v) by
      unfold Score.density; fun_prop).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_
  simp only [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  rw [Real.norm_of_nonneg (density_nonneg ht.1 ht.2.ne hv), Score.density, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_self _ (exp_pos _).le) (norm_nonneg (g v))) (sub_nonneg.mpr ht.2.le)

private theorem density_increment {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : Measurable g) (hi : Integrable (fun v => exp (-v) * g v) ray) :
    (∫ v, g v * Score.score v t ∂ray) =
    (∫ v, ∫ u, exp (-u) * exp (-v) * (g (v+t*u) - g v) ∂ray ∂ray) / t := by
  have hd := density_g ht hm hi
  have he := convolution ht.1 ht.2.ne hm hd
  have hm' : Integrable (fun u => weight u * g u.2) rays := by
    simp only [weight, mul_assoc]
    exact (integrableOn_exp_neg_Ioi 0).integrable.mul_prod hi
  have hv : (∫ u, weight u * g u.2 ∂rays) =
      ∫ v, exp (-v) * g v ∂ray := by
    simp only [weight, mul_assoc]
    rw [rays, integral_prod_mul (fun v => exp (-v)) (fun w => exp (-w) * g w),
      show (∫ v, exp (-v) ∂ray) = 1 from integral_exp_neg_Ioi_zero, one_mul]
  have h1 (v : ℝ) : g v * Score.score v t =
      (Score.density t v * g v - exp (-v) * g v) / t := by
    rw [Score.score]
    ring
  simp_rw [h1]
  rw [integral_div, integral_sub hd hi, ← he.2, ← hv, ← integral_sub he.1 hm']
  refine congrArg (· / t) ?_
  have h2 (u : ℝ × ℝ) : weight u * g (u.2+t*u.1) - weight u * g u.2 =
      weight u * (g (u.2+t*u.1) - g u.2) := by ring
  have h3 : Integrable (fun u => weight u * (g (u.2+t*u.1) - g u.2)) rays :=
    (he.1.sub hm').congr (Filter.Eventually.of_forall h2)
  simp_rw [h2]
  rw [rays, integral_prod_symm _ h3]
  rfl

theorem affine_score {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ v, exp (-v) * (centered v * log (a+b*v)) ∂ray) =
      ∫ t, (∫ v, ∫ u, exp (-u) * exp (-v) * log (1+b*t*u/(a+b*v))
        ∂ray ∂ray) / t ∂unit := by
  have h := Score.score_log_affine ha hb
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)) (h.trans ?_)
  · unfold centered
    ring
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  refine (density_increment ht (g := fun v => log (a+b*v)) (by fun_prop) (ln_aff_int ha hb)).trans ?_
  refine congrArg (· / t) (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun v hv => integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)))
  have hp : 0 < t := ht.1
  have hq : 0 < u := hu
  have hr : 0 < v := hv
  dsimp only
  rw [← log_div (by positivity) (by positivity)]
  congr 2
  field_simp
  ring

private theorem log_score_major : IntegrableOn (Score.majorant log) (Ioi 0) := by
  have h₀ := (integrableOn_exp_neg_Ioi 0).integrable
  have h₁ := Score.log_moment_integrable.integrable
  have h₂ := Ratio.score_pow_integrable 2
  let c := ∫ v in Ioi (0:ℝ), ‖log v * exp (-v)‖
  let γ := Real.eulerMascheroniConstant
  refine (((h₂.sub (h₀.const_mul (γ^2))).sub (h₁.const_mul (2*γ))).add
    (h₁.norm.const_mul c)).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Score.majorant, Pi.add_apply, Pi.sub_apply, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  dsimp only [γ, c]
  simp only [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  linear_combination -exp (-u) * (sq_abs (log u))

theorem log_score :
    (∫ v, exp (-v) * (centered v * log v) ∂ray) =
      ∫ t, (∫ v, ∫ u, exp (-u) * exp (-v) * log (1+t*u/v)
        ∂ray ∂ray) / t ∂unit := by
  have h := (Score.score_test measurable_log log_score_major).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)) (h.trans ?_)
  · unfold centered
    ring
  have hi : Integrable (fun v => exp (-v) * log v) ray :=
    Score.log_moment_integrable.integrable.congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  refine (density_increment ht measurable_log hi).trans ?_
  refine congrArg (· / t) (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun v hv => integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)))
  have hp : 0 < t := ht.1
  have hq : 0 < u := hu
  have hr : 0 < v := hv
  dsimp only
  rw [← log_div (by positivity) hr.ne', add_div, div_self hr.ne']

end LadderBox.Obs
end
