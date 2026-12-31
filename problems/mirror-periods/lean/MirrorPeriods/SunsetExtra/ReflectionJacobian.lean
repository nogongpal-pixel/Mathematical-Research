module

public import MirrorPeriods.SunsetExtra.ReflectionCube
public import MirrorPeriods.SunsetExtra.ReflectionBounds

/-!
# The angular change of variables and its determinant
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set Real
open scoped Topology

def reflectionSlope (h t : ℝ) : ℝ := h / π * (√(1 - (h*t)^2))⁻¹

def reflectionJac {n : ℕ} (h : ℝ) (y : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => reflectionSlope h (y i) • ContinuousLinearMap.proj i)

variable {n : ℕ} {t h δ : ℝ} {y : Fin n → ℝ}

theorem reflectionSlope_deriv (ht : |h * t| < 1) :
    HasDerivAt (fun s => arcsin (h*s) / π) (reflectionSlope h t) t := by
  obtain ⟨hl,hu⟩ := abs_lt.mp ht
  have hd := ((hasDerivAt_arcsin hl.ne' hu.ne).comp t
    ((hasDerivAt_id' t).const_mul h)).div_const π
  convert hd using 1
  · rfl
  unfold reflectionSlope
  ring

theorem reflectionChart_deriv (hh : 0 < h) (hh' : h ≤ 1)
    (hy : y ∈ reflectionBall n) :
    HasFDerivAt (reflectionChart h) (reflectionJac h y) y := by
  unfold reflectionChart reflectionJac
  apply hasFDerivAt_pi.mpr
  intro i
  exact (reflectionSlope_deriv (reflectionChart_coord hh hh' hy i)).comp_hasFDerivAt
    (𝕜 := ℝ) (f := fun x : Fin n → ℝ => x i) y (hasFDerivAt_apply (𝕜 := ℝ) i y)

theorem reflectionJac_det (h : ℝ) (y : Fin n → ℝ) :
    (reflectionJac h y).det = (h / π)^n * ∏ i, (√(1 - (h*y i)^2))⁻¹ := by
  let f (i : Fin n) : ℝ →ₗ[ℝ] ℝ := reflectionSlope h (y i) • LinearMap.id
  change LinearMap.det (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) = _
  rw [LinearMap.det_pi]
  simp [f,div_pow,reflectionSlope,Finset.prod_mul_distrib]

theorem reflectionJac_nonneg (hh : 0 < h) (y : Fin n → ℝ) :
    0 ≤ (reflectionJac h y).det := by
  rw [reflectionJac_det]
  exact mul_nonneg (pow_nonneg (div_pos hh pi_pos).le n)
    (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (sqrt_nonneg _))

theorem reflectionTail_ball (hn : 0 < n) (hh : 0 < h) (hh' : h ≤ 1)
    (hδ : 2*h^2 = (n:ℝ)*δ) (hp : 0 < δ) (hd : δ < 1) :
    reflectionTail n ((1-δ)^2) =
      2 * ∫ y in reflectionBall n, (reflectionJac h y).det *
        capWeight (1-δ) (1-δ*reflectionNormSq y) := by
  rw [reflectionTail_cube hn (sub_pos.mpr hd),← reflectionChart_image hn hh hh' hδ hp]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (reflectionBall_measurable n)
    (fun _ hy => (reflectionChart_deriv hh hh' hy).hasFDerivWithinAt) (reflectionChart_inj hh hh')]
  congr 1
  apply setIntegral_congr_fun (reflectionBall_measurable n)
  intro y hy
  simp only [abs_of_nonneg (reflectionJac_nonneg hh y),smul_eq_mul,
    reflectionC_chart hn hh hh' hδ hy]

def reflectionRealIntegrand (δ : ℝ) (y : Fin n → ℝ) : ℝ :=
  (1 - δ * reflectionNormSq y) /
    (√(1 - reflectionNormSq y) * √(2 - δ * (1 + reflectionNormSq y))) *
    ∏ i, (√(1 - n*δ*(y i)^2/2))⁻¹

theorem reflectionCap_den (hd : δ < 1) (hp : 0 < δ) (hy : y ∈ reflectionBall n) :
    0 < 2 - δ * (1 + reflectionNormSq y) := by
  have h : reflectionNormSq y < 1 := hy
  linarith only [mul_lt_of_lt_one_right hp h,hd]

theorem capWeight_density (hp : 0 < δ) (hy : y ∈ reflectionBall n) :
    capWeight (1-δ) (1-δ*reflectionNormSq y) =
      (√δ)⁻¹ * ((1-δ*reflectionNormSq y) /
        (√(1-reflectionNormSq y) * √(2-δ*(1+reflectionNormSq y)))) := by
  have hl := mul_lt_of_lt_one_right hp (show reflectionNormSq y < 1 from hy)
  have he : (1-δ*reflectionNormSq y)^2 - (1-δ)^2 =
      δ * ((1-reflectionNormSq y) * (2-δ*(1+reflectionNormSq y))) := by
    ring
  rw [capWeight,ite_eq_left (by linarith only [hl]),he,Real.sqrt_mul hp.le,
    Real.sqrt_mul (sub_nonneg.mpr (show reflectionNormSq y < 1 from hy).le)]
  rw [div_eq_mul_inv,mul_inv]; ring

theorem reflectionJac_density (hδ : 2*h^2 = (n:ℝ)*δ) (hp : 0 < δ)
    (hy : y ∈ reflectionBall n) :
    (reflectionJac h y).det * capWeight (1-δ) (1-δ*reflectionNormSq y) =
      ((h/π)^n / √δ) * reflectionRealIntegrand δ y := by
  have he (i : Fin n) : (h*y i)^2 = n * δ * (y i)^2 / 2 := by
    rw [mul_pow,← hδ]; ring
  rw [reflectionJac_det,capWeight_density hp hy,reflectionRealIntegrand]
  simp only [he,div_eq_mul_inv]
  ring

theorem reflectionReal_cast (hp : 0 < δ) (hd : δ < 1) (hc : (n:ℝ)*δ ≤ 2)
    (hy : y ∈ reflectionBall n) :
    reflectionIntegrand n (-(δ:ℂ)) y = (reflectionRealIntegrand δ y:ℂ) := by
  have h (i : Fin n) : 0 ≤ 1 - (n:ℝ)*δ*(y i)^2/2 := by
    have ht := (reflectionNormSq_coord y i).trans_lt (show reflectionNormSq y < 1 from hy)
    linarith only [mul_le_mul_of_nonneg_left ht.le (show 0 ≤ (n:ℝ)*δ by positivity),hc]
  unfold reflectionIntegrand reflectionRealIntegrand
  rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_prod,
    ← reflect_sqrt_real (reflectionCap_den hd hp hy).le]
  congr 1
  · push_cast
    simp only [neg_mul,← sub_eq_add_neg]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.ofReal_inv,← reflect_sqrt_real (h i)]
  push_cast
  simp only [mul_neg,neg_mul,neg_div,← sub_eq_add_neg]

theorem reflection_G_real (hp : 0 < δ) (hd : δ < 1) (hc : (n:ℝ)*δ ≤ 2) :
    G n (-(δ:ℂ)) = ((∫ y in reflectionBall n, reflectionRealIntegrand δ y : ℝ):ℂ) := by
  rw [G,← integral_complex_ofReal]
  exact setIntegral_congr_fun (reflectionBall_measurable n)
    (fun _ hy => reflectionReal_cast hp hd hc hy)

theorem reflectionTail_scaled (hn : 0 < n) (hp : 0 < δ) (hd : δ < 1)
    (hc : (n:ℝ)*δ ≤ 2) :
    reflectionTail n ((1-δ)^2) =
      2 * ((√((n:ℝ)*δ/2) / π)^n / √δ) *
      ∫ y in reflectionBall n, reflectionRealIntegrand δ y := by
  have hh : 0 < √((n:ℝ)*δ/2) := by
    positivity
  have hh' : √((n:ℝ)*δ/2) ≤ 1 := by
    exact Real.sqrt_le_one.mpr (by linarith)
  have hδ : 2 * (√((n:ℝ)*δ/2))^2 = (n:ℝ)*δ := by
    rw [sq_sqrt (by positivity)]; ring
  rw [reflectionTail_ball hn hh hh' hδ hp hd,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  exact setIntegral_congr_fun (reflectionBall_measurable n)
    (fun _ hy => reflectionJac_density hδ hp hy)

def reflectionTailConstant (n : ℕ) : ℝ := 2 * (√(2*(n:ℝ)) / (2*π))^n

theorem reflectionTailConstant_pos (hn : 0 < n) : 0 < reflectionTailConstant n := by
  unfold reflectionTailConstant
  positivity

theorem reflectionTailConstant_eq (n : ℕ) :
    2 * π * reflectionTailConstant n = reflectionConstant n := by
  unfold reflectionTailConstant reflectionConstant
  ring

theorem reflection_scale (n : ℕ) (hp : 0 < δ) :
    2 * ((√((n:ℝ)*δ/2) / π)^n / √δ) = reflectionTailConstant n * δ ^ alpha n := by
  have hs : √((n:ℝ)*δ/2) / π = √(2*(n:ℝ)) / (2*π) * √δ := by
    rw [show (n:ℝ)*δ/2 = 2*n*δ / 2^2 by ring,Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
    ring
  rw [hs,mul_pow,reflectionTailConstant,show alpha n = 1/2*(n:ℝ) - 1/2 by unfold alpha; ring,
    Real.rpow_sub hp,Real.rpow_mul_natCast hp.le,← Real.sqrt_eq_rpow]
  ring

/-- The exact tail law for the squared normalized walk length. -/
theorem reflectionTail_formula (hn : 4 ≤ n) (hp : 0 < δ) (hd : δ < 1)
    (hc : (n:ℝ)*δ ≤ 2) :
    (reflectionTail n ((1-δ)^2) : ℂ) =
      (reflectionTailConstant n : ℂ) * (δ:ℂ) ^ (alpha n:ℂ) * G n (-(δ:ℂ)) := by
  rw [reflectionTail_scaled (by omega : 0 < n) hp hd hc,reflection_scale n hp,
    reflection_G_real hp hd hc]
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_cpow hp.le]

end MirrorPeriods.Sunset
