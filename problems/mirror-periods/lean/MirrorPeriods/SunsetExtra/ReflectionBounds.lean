module

public import MirrorPeriods.SunsetExtra.ReflectionWeight
public import MirrorPeriods.SunsetExtra.AmbientDominated

/-!
# Analyticity and uniform bounds in the reflected variable
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set
open scoped Topology Real

def reflectionDomain (n : ℕ) : Set ℂ := {R | -1 / (n:ℝ) < R.re}

variable {n : ℕ} {R z : ℂ} {y : Fin n → ℝ}

theorem reflect_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  unfold Complex.sqrt
  rw [← Complex.cpow_mul_nat]
  norm_num

theorem reflect_sqrt_norm (z : ℂ) : ‖Complex.sqrt z‖ = √‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),← norm_pow,reflect_sqrt_sq]

theorem reflect_sqrt_real {t : ℝ} (ht : 0 ≤ t) :
    Complex.sqrt (t:ℂ) = (√t:ℂ) := by
  exact Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ht)

theorem reflect_sqrt_nonzero (hz : 0 < z.re) : Complex.sqrt z ≠ 0 := by
  intro he
  have h : z = 0 := by
    rw [← reflect_sqrt_sq z,he,zero_pow (by decide : 2 ≠ 0)]
  exact hz.ne' (by rw [h,Complex.zero_re])

theorem reflect_sqrt_analytic (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.sqrt z :=
  Complex.differentiableOn_sqrt.analyticAt
    (Complex.isOpen_slitPlane.mem_nhds (Complex.mem_slitPlane_iff.mpr (Or.inl hz)))

theorem reflect_sqrt_inv_le (hz : 1/2 ≤ z.re) : ‖(Complex.sqrt z)⁻¹‖ ≤ 2 := by
  rw [norm_inv,reflect_sqrt_norm]
  have h₁ : 1/2 ≤ √‖z‖ := by
    rw [Real.le_sqrt (by norm_num) (norm_nonneg _)]
    linarith [Complex.re_le_norm z]
  exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)

theorem reflectionDomain_open (n : ℕ) : IsOpen (reflectionDomain n) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem reflectionDomain_right (hn : 4 ≤ n) (hR : 0 ≤ R.re) : R ∈ reflectionDomain n := by
  exact (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) (by positivity : 0 < (n:ℝ))).trans_le hR

theorem reflectionDomain_mult (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n) :
    -1 < (n:ℝ) * R.re := by
  rw [mul_comm]; exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hR

theorem reflection_main_re (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n)
    (hy : y ∈ reflectionBall n) :
    1/2 ≤ (2 + R * (1 + (reflectionNormSq y : ℂ))).re := by
  simp only [Complex.add_re,Complex.re_ofNat,Complex.mul_re,Complex.one_re,Complex.ofReal_re,
    Complex.add_im,Complex.ofReal_im,Complex.one_im,zero_add,mul_zero,sub_zero]
  have hy' : reflectionNormSq y < 1 := hy
  by_cases hr : 0 ≤ R.re
  · have h := mul_nonneg hr (add_nonneg zero_le_one (reflectionNormSq_nonneg y))
    linarith only [h]
  have h : 1 + reflectionNormSq y ≤ (n:ℝ) := by
    linarith only [hy',show (4:ℝ) ≤ (n:ℝ) by exact_mod_cast hn]
  linarith only [mul_le_mul_of_nonpos_left h (not_le.mp hr).le,reflectionDomain_mult hn hR]

theorem reflection_factor_re (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n)
    (hy : y ∈ reflectionBall n) (i : Fin n) :
    1/2 ≤ (1 + (n:ℂ)*R*(y i:ℂ)^2/2).re := by
  rw [← Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.one_re,Complex.div_ofNat_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,mul_zero,sub_zero]
  have ht := (reflectionNormSq_coord y i).trans_lt (show reflectionNormSq y < 1 from hy)
  linarith only [mul_le_mul_of_nonneg_right (reflectionDomain_mult hn hR).le
    (sq_nonneg (y i)),ht]

theorem reflectionIntegrand_measurable (n : ℕ) (R : ℂ) :
    Measurable (reflectionIntegrand n R) := by
  unfold reflectionIntegrand Complex.sqrt
  fun_prop

theorem reflection_numerator_bound (R : ℂ) (hy : y ∈ reflectionBall n) :
    ‖1 + R * (reflectionNormSq y : ℂ)‖ ≤ 1 + ‖R‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (reflectionNormSq_nonneg y)]
  exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _)
    (show reflectionNormSq y < 1 from hy).le) _

theorem reflection_factor_bound (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n)
    (hy : y ∈ reflectionBall n) :
    ‖∏ i, (Complex.sqrt (1 + (n:ℂ)*R*(y i:ℂ)^2/2))⁻¹‖ ≤ 2^n := by
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => reflect_sqrt_inv_le (reflection_factor_re hn hR hy i))).trans_eq (by simp)

theorem reflectionIntegrand_bound (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n)
    (hy : y ∈ reflectionBall n) :
    ‖reflectionIntegrand n R y‖ ≤ (1+‖R‖) * 2 * 2^n * reflectionWeight y := by
  rw [reflectionIntegrand,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_mul,norm_mul,
    norm_inv (α := ℂ) (↑(√(1-reflectionNormSq y))),Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← mul_assoc,mul_right_comm]
  unfold reflectionWeight
  gcongr
  · exact reflection_numerator_bound _ hy
  · exact reflect_sqrt_inv_le (reflection_main_re hn hR hy)
  · exact reflection_factor_bound hn hR hy

theorem reflect_sqrt_comp {f : ℂ → ℂ} (hf : AnalyticAt ℂ f R)
    (hr : 0 < (f R).re) :
    AnalyticAt ℂ (fun t => Complex.sqrt (f t)) R :=
  (reflect_sqrt_analytic hr).comp hf

theorem reflection_factors_analytic (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n)
    (hy : y ∈ reflectionBall n) :
    AnalyticAt ℂ (fun t => ∏ i, (Complex.sqrt (1 + (n:ℂ)*t*(y i:ℂ)^2/2))⁻¹) R := by
  let f (i : Fin n) (t : ℂ) := (Complex.sqrt (1 + (n:ℂ)*t*(y i:ℂ)^2/2))⁻¹
  have h (i : Fin n) (_ : i ∈ Finset.univ) : AnalyticAt ℂ (f i) R := by
    have hr := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (reflection_factor_re hn hR hy i)
    unfold f
    refine AnalyticAt.fun_inv ?_ (reflect_sqrt_nonzero hr)
    refine reflect_sqrt_comp ?_ hr
    fun_prop
  convert Finset.analyticAt_prod Finset.univ h using 1
  funext t
  simp only [Finset.prod_apply,f]

theorem reflectionIntegrand_analytic (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n)
    (hy : y ∈ reflectionBall n) :
    AnalyticAt ℂ (fun t => reflectionIntegrand n t y) R := by
  unfold reflectionIntegrand
  refine AnalyticAt.fun_mul ?_ (reflection_factors_analytic hn hR hy)
  have hr := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (reflection_main_re hn hR hy)
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr (show reflectionNormSq y < 1 from hy))
  refine AnalyticAt.fun_div ?_ ?_ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
    (reflect_sqrt_nonzero hr))
  · fun_prop
  refine AnalyticAt.fun_mul analyticAt_const ?_
  refine reflect_sqrt_comp ?_ hr
  fun_prop

theorem reflectionIntegrand_integrable_domain (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n) :
    IntegrableOn (reflectionIntegrand n R) (reflectionBall n) := by
  apply ((reflectionWeight_integrable n).integrableOn.const_mul
    ((1+‖R‖) * 2 * 2^n)).mono' (reflectionIntegrand_measurable n R).aestronglyMeasurable
  exact (ae_restrict_mem (reflectionBall_measurable n)).mono fun _ hy =>
    reflectionIntegrand_bound hn hR hy

theorem reflectionIntegrand_integrable (hn : 4 ≤ n) (hR : 0 ≤ R.re) :
    IntegrableOn (reflectionIntegrand n R) (reflectionBall n) :=
  reflectionIntegrand_integrable_domain hn (reflectionDomain_right hn hR)

theorem G_analytic_domain (hn : 4 ≤ n) (hR : R ∈ reflectionDomain n) : AnalyticAt ℂ (G n) R := by
  let S := reflectionDomain n ∩ {t : ℂ | ‖t‖ < ‖R‖ + 1}
  have hs : S ∈ 𝓝 R := by
    apply inter_mem ((reflectionDomain_open n).mem_nhds hR)
    exact (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖R‖)
  refine analytic_param_integral (F := reflectionIntegrand n) hs
    (fun t _ => (reflectionIntegrand_measurable n t).aestronglyMeasurable)
    ?_ ((reflectionWeight_integrable n).integrableOn.const_mul
      ((1 + (‖R‖+1)) * 2 * 2^n)) ?_
  · exact (ae_restrict_mem (reflectionBall_measurable n)).mono fun _ hy t ht =>
      reflectionIntegrand_analytic hn ht.1 hy
  filter_upwards [ae_restrict_mem (reflectionBall_measurable n)] with y hy t ht
  apply (reflectionIntegrand_bound hn ht.1 hy).trans
  have hw := reflectionWeight_nonneg y
  gcongr
  exact ht.2.le

theorem G_analytic (hn : 4 ≤ n) (hR : 0 ≤ R.re) : AnalyticAt ℂ (G n) R :=
  G_analytic_domain hn (reflectionDomain_right hn hR)

theorem reflectionWeight_integral_pos (n : ℕ) :
    0 < ∫ y : Fin n → ℝ, reflectionWeight y := by
  rw [integral_pos_iff_support_of_nonneg reflectionWeight_nonneg (reflectionWeight_integrable n)]
  apply lt_of_lt_of_le (reflectionBall_positive n)
  apply measure_mono
  intro y hy
  exact (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr
    (show reflectionNormSq y < 1 from hy)))).ne'

theorem reflectionIntegrand_zero (y : Fin n → ℝ) :
    reflectionIntegrand n 0 y = (reflectionWeight y : ℂ) / Complex.sqrt 2 := by
  simp [reflectionIntegrand,reflectionWeight,div_eq_mul_inv,mul_comm]

theorem G_zero (n : ℕ) :
    G n 0 = ((∫ y : Fin n → ℝ, reflectionWeight y : ℝ) : ℂ) / Complex.sqrt 2 := by
  unfold G
  simp only [reflectionIntegrand_zero,integral_div,integral_complex_ofReal]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => reflectionWeight_zero h)]

theorem G_zero_ne (n : ℕ) : G n 0 ≠ 0 := by
  rw [G_zero]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (reflectionWeight_integral_pos n).ne')
    (reflect_sqrt_nonzero (by norm_num))

end MirrorPeriods.Sunset
