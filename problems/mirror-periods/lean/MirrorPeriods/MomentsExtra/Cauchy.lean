module

public import MirrorPeriods.MomentsExtra.Regularity
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Cauchy integrals for the two weighted profiles on the unit interval
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


def cauchy (g : ℝ → ℝ) (t : ℂ) := ∫ u in V, (g u:ℂ) / (t-u)

theorem logistic_image : logistic '' Set.univ = V := by
  ext v
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨(logistic_inside x).pos, (logistic_inside x).lt⟩
  exact fun hv => ⟨unlogistic v, Set.mem_univ _, logistic_unlogistic hv⟩

theorem logistic_inj : Set.InjOn logistic Set.univ :=
  (show Function.LeftInverse unlogistic logistic from unlogistic_logistic).injective.injOn

def Pulls (f g : ℝ → ℝ) : Prop :=
  ∀ x, |logistic x * (logistic x - 1)| * g (logistic x) = f x

theorem base_pulls (g : ℝ → ℝ) : Pulls (termProfile g 0) (baseDensity g) := by
  intro x
  have h := logistic_inside x
  rw [termProfile, baseDensity, unlogistic_logistic, pow_zero, mul_one, abs_mul,
    abs_of_pos h.pos, abs_of_neg (sub_neg.mpr h.lt), neg_sub]
  field_simp [h.sub.ne']

theorem cost_pulls (g : ℝ → ℝ) : Pulls (logTerm g 0) (costDensity g) := by
  intro x
  rw [costDensity, unlogistic_logistic, mul_left_comm, base_pulls g, logTerm]

variable {f g : ℝ → ℝ} {t : ℂ}

theorem Pulls.integrable (h : Pulls f g) (hf : Integrable f) : IntegrableOn g V := by
  rw [← logistic_image,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (logistic_deriv x).hasDerivWithinAt) logistic_inj g, integrableOn_univ]
  simpa only [smul_eq_mul, h _] using! hf

theorem Pulls.cauchy_eq (h : Pulls f g) (ht : t ≠ 0) :
    cauchy g t = stieltjes volume logistic f t⁻¹ / t := by
  rw [cauchy, ← logistic_image, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (logistic_deriv x).hasDerivWithinAt) logistic_inj, setIntegral_univ,
    stieltjes, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.real_smul, ← mul_div_assoc, ← Complex.ofReal_mul, h x, resolv]
  rw [← div_eq_mul_inv, div_div, sub_mul, one_mul, mul_right_comm t⁻¹,
    inv_mul_cancel₀ ht, one_mul]

theorem cutPeriod_integral (s : List ℝ) (ht : t ≠ 0) :
    cutPeriod s t = cauchy (baseDensity (fullProfile s)) t :=
  ((base_pulls _).cauchy_eq ht).symm

theorem cutCost_integral (s : List ℝ) (ht : t ≠ 0) :
    cutCost s t = cauchy (costDensity (fullProfile s)) t :=
  ((cost_pulls _).cauchy_eq ht).symm

structure RegularWeight (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  int : IntegrableOn g V
  localLip : ∀ v ∈ V, LipNear g v

theorem UnitParams.base_weight {s : List ℝ} (hs : UnitParams s) :
    RegularWeight (baseDensity (fullProfile s)) :=
  ⟨hs.law.base_meas, (base_pulls _).integrable (hs.law.int 0), fun _ => hs.law.base_lip⟩

theorem UnitParams.cost_weight {s : List ℝ} (hs : UnitParams s) :
    RegularWeight (costDensity (fullProfile s)) :=
  ⟨hs.law.cost_meas, (cost_pulls _).integrable (hs.law.int_log 0), fun _ => hs.law.cost_lip⟩

def primitive (t : ℂ) :=
  Complex.log (Complex.I * t) - Complex.log (Complex.I * (t-1))

theorem sub_ne_lower (ht : t.im < 0) (x : ℝ) : t - x ≠ 0 := by
  intro he
  exact ht.ne (by rw [sub_eq_zero.mp he, Complex.ofReal_im])

theorem kernel_deriv (ht : t.im < 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ => -Complex.log (Complex.I * (t-u))) (t-x)⁻¹ x := by
  have hp : Complex.I * (t-x) ∈ Complex.slitPlane :=
    Or.inl (by simpa using neg_pos.mpr ht)
  have hh := ((((hasDerivAt_id' x).ofReal_comp.const_sub t).const_mul Complex.I).clog_real hp).neg
  convert! hh using 1
  simp only [Complex.ofReal_one, mul_neg, mul_one, neg_div, neg_neg]
  field_simp [sub_ne_lower ht x]

theorem kernel_cont (ht : t.im < 0) : Continuous (fun x : ℝ => (t-x)⁻¹) :=
  (continuous_const.sub Complex.continuous_ofReal).inv₀ (sub_ne_lower ht)

theorem kernel_integral (ht : t.im < 0) :
    (∫ x in V, (t-x)⁻¹) = primitive t := by
  rw [V, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => kernel_deriv ht x)
      ((kernel_cont ht).intervalIntegrable _ _)]
  simp [primitive, sub_eq_neg_add, add_comm]

theorem primitive_im {u : ℝ} (hu : u ∈ V) : (primitive u).im = π := by
  have h1 : (Complex.I * (u:ℂ)).arg = π/2 :=
    Complex.arg_eq_pi_div_two_iff.mpr (by simpa using hu.1)
  have h2 : (Complex.I * ((u:ℂ)-1)).arg = -(π/2) :=
    Complex.arg_eq_neg_pi_div_two_iff.mpr (by simpa using sub_neg.mpr hu.2)
  rw [primitive, Complex.sub_im, Complex.log_im, Complex.log_im, h1, h2, sub_neg_eq_add,
    add_halves]

theorem primitive_cont {u : ℝ} (hu : u ∈ V) :
    ContinuousAt primitive (u:ℂ) := by
  have h1 : Complex.I * (u:ℂ) ∈ Complex.slitPlane :=
    Or.inr (by simpa using hu.1.ne')
  have h2 : Complex.I * ((u:ℂ)-1) ∈ Complex.slitPlane :=
    Or.inr (by simpa using (sub_neg.mpr hu.2).ne)
  exact ((continuousAt_const.mul continuousAt_id).clog h1).sub
    ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).clog h2)

end MirrorPeriods.Moments
