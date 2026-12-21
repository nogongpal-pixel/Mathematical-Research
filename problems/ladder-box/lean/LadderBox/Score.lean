import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The gamma score kernel from Frullani's integral -/

noncomputable section
namespace LadderBox.Score
open MeasureTheory Real Set Filter Topology
local notation "γ" => Real.eulerMascheroniConstant

/-- The difference of exponentials divided by the integration variable. -/
def fr (v u r : ℝ) := (exp (-v*r) - exp (-u*r)) / r

private theorem exp_mass {v : ℝ} (hv : 0 < v) :
    (∫ r in Ioi (0 : ℝ), exp (-v*r)) = v⁻¹ := by
  simpa [one_div] using integral_exp_mul_Ioi (neg_neg_of_pos hv) 0

private theorem exp_segment {v u r : ℝ} (h : v ≤ u) (hr : 0 < r) :
    (∫ y in Ioo v u, exp (-y*r)) = fr v u r := by
  have hc := intervalIntegral.integral_comp_mul_left (a := v) (b := u) exp (neg_ne_zero.mpr hr.ne')
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo, integral_exp, smul_eq_mul] at hc
  have e (y : ℝ) : -y*r = -r*y := by ring
  simp_rw [fr, e, hc]
  ring

private theorem inner_congr {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : Integrable (Function.uncurry f) ((volume.restrict s).prod (volume.restrict (Ioi 0))))
    (he : EqOn (fun y => ∫ x in s, f x y) g (Ioi (0:ℝ))) :
    IntegrableOn g (Ioi 0) := by
  have hi : Integrable (fun y => ∫ x in s, f x y) (volume.restrict (Ioi 0)) :=
    h.integral_prod_right
  exact hi.congr ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => he hy)

set_option maxHeartbeats 200000 in
private theorem ordered_fr {v u : ℝ} (hv : 0 < v) (h : v ≤ u) :
    IntegrableOn (fr v u) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), fr v u r) = log u - log v ∧
    (∫ r in Ioi (0 : ℝ), ‖fr v u r‖) = ‖log u - log v‖ := by
  have hy : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo v u) :=
    (ContinuousOn.integrableOn_Icc (show ContinuousOn (fun y : ℝ => y⁻¹) (Icc v u)
      from continuousOn_id.inv₀ (fun _ hy => (hv.trans_le hy.1).ne'))).mono_set Ioo_subset_Icc_self
  let F (y r : ℝ) := exp (-y*r)
  have hm : Measurable (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hj : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo v u)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hyy
      exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (hv.trans hyy.1)) 0
    refine hy.integrable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hyy
    simp only [Function.uncurry, F, norm_of_nonneg (exp_pos _).le]
    exact (exp_mass (hv.trans hyy.1)).symm
  have he : EqOn (fun r => ∫ y in Ioo v u, F y r) (fr v u) (Ioi 0) :=
    fun _ hr => exp_segment h hr
  have hval : (∫ r in Ioi (0 : ℝ), fr v u r) = log u - log v := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), ∫ y in Ioo v u, F y r := setIntegral_congr_fun measurableSet_Ioi he.symm
      _ = ∫ y in Ioo v u, ∫ r in Ioi (0 : ℝ), F y r := (integral_integral_swap hj).symm
      _ = ∫ y in Ioo v u, y⁻¹ := setIntegral_congr_fun measurableSet_Ioo fun _ hy =>
        exp_mass (hv.trans hy.1)
      _ = _ := by rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
        integral_inv_of_pos hv (hv.trans_le h), log_div (hv.trans_le h).ne' hv.ne']
  refine ⟨inner_congr hj he, hval, ?_⟩
  rw [norm_of_nonneg (sub_nonneg.mpr (log_le_log hv h)), ← hval]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => norm_of_nonneg ?_)
  exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (le_of_lt hr)))) (le_of_lt hr)

/-- Frullani's identity and the sharp absolute-integral formula. -/
theorem frullani {v u : ℝ} (hv : 0 < v) (hu : 0 < u) :
    IntegrableOn (fr v u) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), fr v u r) = log u - log v ∧
    (∫ r in Ioi (0 : ℝ), ‖fr v u r‖) = ‖log u - log v‖ := by
  rcases le_total v u with h | h
  · exact ordered_fr hv h
  · obtain ⟨hi, he, hn⟩ := ordered_fr hu h
    have hs : fr v u = (fun r => -fr u v r) := by funext r; rw [fr, fr, ← neg_div, neg_sub]
    rw [hs]
    refine ⟨hi.integrable.neg, ?_, ?_⟩
    · rw [integral_neg, he, neg_sub]
    · simp only [norm_neg, hn, norm_sub_rev (log u)]

/-- First logarithmic moment of the unit exponential law. -/
theorem log_moment : (∫ v in Ioi (0 : ℝ), log v * exp (-v)) = -γ := by
  have he : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral :=
    ((Complex.continuous_re.continuousAt (x := (1 : ℂ))).eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mono fun _ hs =>
        Complex.Gamma_eq_integral hs
  have h := ((Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)).congr_of_eventuallyEq he)
    |>.unique Complex.hasDerivAt_Gamma_one
  apply Complex.ofReal_injective
  simpa only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_neg] using h

theorem log_moment_integrable : IntegrableOn (fun v => log v * exp (-v)) (Ioi 0) :=
  of_not_not fun hn => (show -γ ≠ 0 by linarith [Real.one_half_lt_eulerMascheroniConstant])
    (log_moment.symm.trans (integral_undef hn))

/-- Rational minus exponential kernel before transforming back to t. -/
def kernel (u r : ℝ) := ((1+r)⁻¹ - exp (-u*r))/r

private def mixed (u v r : ℝ) := fr v u r * exp (-v)

private theorem mixed_integrable {u : ℝ} (hu : 0 < u) :
    Integrable (Function.uncurry (mixed u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (Function.uncurry (mixed u)) := by
    unfold Function.uncurry mixed fr
    fun_prop
  have hi := ((integrableOn_exp_neg_Ioi 0).integrable.const_mul (log u)).sub
    log_moment_integrable
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (frullani hv hu).1.integrable.mul_const (exp (-v))
  refine hi.norm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  simp only [Function.uncurry, mixed, norm_mul, integral_mul_const, (frullani hv hu).2.2,
    Pi.sub_apply, ← sub_mul]

private theorem mixed_inner {u r : ℝ} (hr : 0 < r) :
    (∫ v in Ioi (0 : ℝ), mixed u v r) = kernel u r := by
  have he (v : ℝ) : mixed u v r =
      (exp (-(1+r)*v) - exp (-u*r) * exp (-v)) / r := by
    rw [mixed, fr, div_mul_eq_mul_div, sub_mul, ← exp_add,
      show -v*r + -v = -(1+r)*v by ring]
  simp_rw [he]
  rw [integral_div, integral_sub (integrableOn_exp_mul_Ioi
    (neg_neg_of_pos (add_pos zero_lt_one hr)) 0) ((integrableOn_exp_neg_Ioi 0).integrable.const_mul _),
    exp_mass (add_pos zero_lt_one hr), integral_const_mul, integral_exp_neg_Ioi_zero,
    mul_one, kernel]

/-- Averaging Frullani's formula over one exponential variable. -/
theorem score_kernel {u : ℝ} (hu : 0 < u) :
    IntegrableOn (kernel u) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), kernel u r) = log u + γ := by
  have h := mixed_integrable hu
  have he : EqOn (fun r => ∫ v in Ioi (0 : ℝ), mixed u v r) (kernel u) (Ioi 0) :=
    fun _ hr => mixed_inner hr
  refine ⟨inner_congr h he, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, ← integral_integral_swap h]
  calc
    _ = ∫ v in Ioi (0 : ℝ), log u * exp (-v) - log v * exp (-v) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [show (fun r => mixed u v r) = (fun r => fr v u r * exp (-v)) from rfl,
        integral_mul_const, (frullani hv hu).2.1, sub_mul]
    _ = _ := by rw [integral_sub ((integrableOn_exp_neg_Ioi 0).integrable.const_mul _)
      log_moment_integrable, integral_const_mul, integral_exp_neg_Ioi_zero, log_moment,
      mul_one, sub_neg_eq_add]

theorem kernel_bound {u : ℝ} (hu : 0 < u) :
    (∫ r in Ioi (0 : ℝ), ‖kernel u r‖) ≤
      ∫ v in Ioi (0 : ℝ), ‖log u - log v‖ * exp (-v) := by
  have h := mixed_integrable hu
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), ‖mixed u v r‖ := by
      refine integral_mono_ae (score_kernel hu).1.integrable.norm h.integral_norm_prod_right ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [← mixed_inner hr]
      exact norm_integral_le_integral_norm _
    _ = ∫ v in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), ‖mixed u v r‖ :=
      (integral_integral_swap (f := fun v r => ‖mixed u v r‖) h.norm).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioi fun v hv => by
      simp only [mixed, norm_mul, integral_mul_const, (frullani hv hu).2.2,
        norm_of_nonneg (exp_pos _).le]

/-- Convolution density for two exponential variables of scales 1 and t
when 0 < t < 1. -/
def density (t u : ℝ) := (exp (-u) - exp (-u/t))/(1-t)

/-- Difference quotient of the density with the scale-zero law removed. -/
def score (u t : ℝ) := (density t u - exp (-u))/t

private theorem substitute (u : ℝ) :
    (IntegrableOn (score u) (Ioo 0 1) ↔
      IntegrableOn (fun r => exp (-u)*kernel u r) (Ioi 0)) ∧
    (∫ t in Ioo (0 : ℝ) 1, score u t) = exp (-u) * ∫ r in Ioi (0 : ℝ), kernel u r ∧
    (∫ t in Ioo (0 : ℝ) 1, ‖score u t‖) = exp (-u) * ∫ r in Ioi (0 : ℝ), ‖kernel u r‖ := by
  let T (r : ℝ) := (1+r)⁻¹
  have img : T '' Ioi 0 = Ioo 0 1 := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun r hr => ?_)) (fun t ht => ?_)
    · exact ⟨inv_pos.mpr (add_pos zero_lt_one hr),
        inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hr)⟩
    · refine ⟨t⁻¹-1, sub_pos.mpr (one_lt_inv₀ ht.1 |>.mpr ht.2), ?_⟩
      simp [T]
  have der : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt T (-1/(1+r)^2) (Ioi 0) r :=
    fun r hr => (((hasDerivAt_id' r).const_add (1 : ℝ)).inv (add_pos zero_lt_one hr).ne').hasDerivWithinAt
  have inj : InjOn T (Ioi 0) := fun _ _ _ _ h => add_left_cancel (inv_injective h)
  have he : EqOn (fun r => |-1/(1+r)^2| • score u (T r))
      (fun r => exp (-u) * kernel u r) (Ioi 0) := by
    intro r hr
    have hr' : 0 < r := hr
    have hs : 1 - (1+r)⁻¹ ≠ 0 := (sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hr'))).ne'
    have he' : -u/(1+r)⁻¹ = -u + -u*r := by rw [div_inv_eq_mul]; ring
    simp only [smul_eq_mul, abs_div, abs_neg, abs_one,
      abs_of_nonneg (sq_nonneg (1+r)), T, score, density, kernel, he', exp_add]
    field_simp [hr'.ne']
    ring
  rw [← img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi der inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj,
    ← integral_const_mul, ← integral_const_mul]
  refine ⟨integrableOn_congr_fun he measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he,
    setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_⟩
  simpa only [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs,
    abs_of_pos (exp_pos _)] using congrArg norm (he hr)

theorem convolution_score {u : ℝ} (hu : 0 < u) :
    IntegrableOn (score u) (Ioo 0 1) ∧
    (∫ t in Ioo (0 : ℝ) 1, score u t) = exp (-u) * (log u + γ) :=
  ⟨(substitute u).1.mpr ((score_kernel hu).1.integrable.const_mul _),
    (substitute u).2.1.trans (congrArg (exp (-u) * ·) (score_kernel hu).2)⟩

theorem convolution_bound {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioo (0 : ℝ) 1, ‖score u t‖) ≤
      exp (-u) * (‖log u‖ + ∫ v in Ioi (0 : ℝ), ‖log v * exp (-v)‖) := by
  rw [(substitute u).2.2]
  refine mul_le_mul_of_nonneg_left ((kernel_bound hu).trans ?_) (exp_pos _).le
  have h₀ := (integrableOn_exp_neg_Ioi 0).integrable.const_mul (‖log u‖)
  have h₁ := log_moment_integrable.integrable.norm
  have h₂ := (((integrableOn_exp_neg_Ioi 0).integrable.const_mul (log u)).sub
    log_moment_integrable).norm
  calc
    _ ≤ ∫ v in Ioi (0 : ℝ), ‖log u‖ * exp (-v) + ‖log v * exp (-v)‖ := by
      refine integral_mono_ae ?_ (h₀.add h₁) (ae_of_all _ (fun v => ?_))
      · simpa only [Pi.sub_apply, ← sub_mul, norm_mul, norm_of_nonneg (exp_pos _).le] using h₂
      · dsimp only
        rw [norm_mul, norm_of_nonneg (exp_pos _).le, ← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (exp_pos _).le
    _ = _ := by rw [integral_add h₀ h₁, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

end LadderBox.Score
end
