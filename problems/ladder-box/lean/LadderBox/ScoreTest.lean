import LadderBox.GammaMoments
import LadderBox.Score

/-! # Integrating the score density against an observable -/
noncomputable section
namespace LadderBox.Score
open MeasureTheory Real Set
local notation "γ" => Real.eulerMascheroniConstant

/-- Quantitative integrability hypothesis for the signed density. -/
def majorant (g : ℝ → ℝ) (u : ℝ) :=
  ‖g u‖ * (exp (-u) * (‖log u‖ + ∫ v in Ioi (0:ℝ), ‖log v * exp (-v)‖))

theorem score_test {g : ℝ → ℝ} (hg : Measurable g)
    (hi : IntegrableOn (majorant g) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ => g p.1 * score p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) ∧
    (∫ u in Ioi (0 : ℝ), g u * (exp (-u) * (log u + γ))) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ), g u * score u t := by
  let f := fun u t => g u * score u t
  have hm : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f score density
    fun_prop
  have hj : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
      (convolution_score hu).1.integrable.const_mul (g u), ?_⟩
    refine hi.integrable.mono' hm.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [Function.uncurry, f, norm_mul, integral_const_mul]
    rw [norm_norm, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (convolution_bound hu) (norm_nonneg _)
  refine ⟨hj, Eq.trans ?_ (integral_integral_swap (f := f) hj)⟩
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by
    simp only [f, integral_const_mul, (convolution_score hu).2]


private theorem log_major {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    ‖log (a+b*u)‖ ≤ (‖log a‖ + ‖log (a+b)‖) + ‖log u‖ := by
  have h₁ := log_le_log ha (le_add_of_nonneg_right (mul_pos hb hu).le)
  have h₂ : log (a+b*u) ≤ log (a+b) + ‖log u‖ := by
    rcases le_total u 1 with h | h
    · exact (log_le_log (by positivity)
        (add_le_add_left (mul_le_of_le_one_right hb.le h) a)).trans
        (le_add_of_nonneg_right (norm_nonneg (log u)))
    · rw [Real.norm_of_nonneg (log_nonneg h), ← log_mul (by positivity) hu.ne']
      exact log_le_log (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left h ha.le])
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [norm_nonneg (log (a+b)), norm_nonneg (log u), neg_le_abs (log a),
      Real.norm_eq_abs (log a)]
  · linarith [le_abs_self (log (a+b)), Real.norm_eq_abs (log (a+b)), norm_nonneg (log a)]

private theorem log_env (A B : ℝ) :
    IntegrableOn (fun u => (A + ‖log u‖) * (exp (-u) * (‖log u‖ + B))) (Ioi 0) := by
  have h₀ := (integrableOn_exp_neg_Ioi 0).integrable
  have h₁ := log_moment_integrable.integrable
  have h₂ := Ratio.score_pow_integrable 2
  refine (((h₂.add (h₀.const_mul (A*B-γ^2))).sub (h₁.const_mul (2*γ))).add
    (h₁.norm.const_mul (A+B))).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  linear_combination -exp (-u) * (sq_abs (log u))

theorem score_log_affine {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), log (a+b*u) * (exp (-u) * (log u + γ))) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ), log (a+b*u) * score u t := by
  refine (score_test (g := fun u => log (a+b*u)) (by fun_prop) ?_).2
  let C := ∫ v in Ioi (0:ℝ), ‖log v * exp (-v)‖
  have hc : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  refine (log_env (‖log a‖ + ‖log (a+b)‖) C).integrable.mono'
    (show Measurable (majorant (fun u => log (a+b*u))) by unfold majorant; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  unfold majorant
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (exp_pos _).le
    (add_nonneg (norm_nonneg _) hc)))]
  exact mul_le_mul_of_nonneg_right (log_major ha hb hu) (by positivity)

end LadderBox.Score
end
