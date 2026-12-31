module

public import MirrorPeriods.SunsetExtra.AmbientKDeriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Reflection of the Bessel integral across its stationary point
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open Set


variable {u x : ℝ}

theorem kReflection_image (hu : 0 < u) :
    (fun x : ℝ => u^2/x) '' Ioi u = Ioo 0 u := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hp : 0 < t := hu.trans ht
    refine ⟨by positivity, (div_lt_iff₀ hp).mpr ?_⟩
    rw [sq]
    exact mul_lt_mul_of_pos_left ht hu
  rintro ⟨hx, hx'⟩
  refine ⟨u^2/x, (lt_div_iff₀ hx).mpr ?_, div_div_cancel₀ (pow_ne_zero 2 hu.ne')⟩
  rw [sq]
  exact mul_lt_mul_of_pos_left hx' hu

theorem kReflection_deriv (hu : 0 < u) (hx : u < x) :
    HasDerivAt (fun s : ℝ => u^2/s) (-(u^2/x^2)) x := by
  convert! (hasDerivAt_const x (u^2)).div (hasDerivAt_id' x) (hu.trans hx).ne' using 1
  simp [neg_div]

theorem kReflection_invariant (hu : 0 < u) (hx : u < x) :
    |-(u^2/x^2)| • kCore 1 (u^2:ℝ) (u^2/x) = kCore 1 (u^2:ℝ) x := by
  have hn : ((u^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hu.ne')
  have hm : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu.trans hx).ne'
  rw [abs_neg, abs_of_nonneg (by positivity), Complex.real_smul, kCore, kCore,
    Complex.ofReal_div, Complex.ofReal_div, div_div_cancel₀ hn]
  rw [show -((↑(u^2:ℝ):ℂ) / x) - x = -↑x - ↑(u^2:ℝ)/x by ring,
    Complex.ofReal_pow x]
  field_simp

theorem kReflection_half (hu : 0 < u) :
    (∫ x in Ioc 0 u, kCore 1 (u^2:ℝ) x) = ∫ x in Ioi u, kCore 1 (u^2:ℝ) x := by
  have hinj : Set.InjOn (fun x : ℝ => u^2/x) (Ioi u) := by
    intro x hx y hy h
    have he := congrArg (fun t : ℝ => u^2/t) h
    simpa only [div_div_cancel₀ (pow_ne_zero 2 hu.ne')] using he
  rw [integral_Ioc_eq_integral_Ioo, ← kReflection_image hu,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun _ hx => (kReflection_deriv hu hx).hasDerivWithinAt) hinj]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hx => kReflection_invariant hu hx)

theorem besselK_half (hu : 0 < u) :
    besselK (u^2:ℝ) = ∫ x in Ioi u, kCore 1 (u^2:ℝ) x := by
  have hi : IntegrableOn (kCore 1 (u^2:ℝ)) (Ioi 0) :=
    kCore_int 1 (by rw [Complex.ofReal_re]; positivity)
  rw [besselK, kIntegral, posAxis, ← Ioc_union_Ioi_eq_Ioi hu.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hu.le)),
    kReflection_half hu]
  ring

def kTail (u x : ℝ) : ℂ :=
  (((1-u^2/x^2)*Real.log x:ℝ):ℂ) * kCore 0 (u^2:ℝ) x

@[fun_prop] theorem kTail_meas (u : ℝ) : Measurable (kTail u) := by
  unfold kTail; fun_prop

theorem kTail_bound (hu : 0 < u) (hx : u < x) :
    ‖kTail u x‖ ≤ |Real.log x| * Real.exp (-x) := by
  have hp := hu.trans hx
  have hl : u^2/x^2 ≤ 1 := (div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ hu.le hx.le 2)
  rw [kTail, norm_mul, kCore_norm 0 _ hp, pow_zero, div_one, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
    (Real.exp_pos _).le (abs_nonneg _)
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))

theorem kTail_int (hu : 0 < u) : IntegrableOn (kTail u) (Ioi u) := by
  have h₁ : IntegrableOn (logMass 0 1 1) (Ioi 0) := logMass_int _ _ zero_lt_one
  refine (h₁.mono_set (Ioi_subset_Ioi hu.le)).mono'
    (kTail_meas u).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa [logMass, logSize] using kTail_bound hu ht

theorem kTail_deriv (u : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (Real.log x:ℂ) * kCore 0 (u^2:ℝ) x)
      (kCore 1 (u^2:ℝ) x - kTail u x) x := by
  convert! ((Real.hasDerivAt_log hx.ne').ofReal_comp.mul
    (kCore_real_deriv (u^2:ℝ) hx)) using 1
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  simp only [kCore, kTail]
  push_cast
  field_simp
  ring

theorem kTail_top (u : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x:ℂ) * kCore 0 (u^2:ℝ) x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (logMass_top 0 1 zero_lt_one)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [norm_mul, kCore_norm 0 _ ht, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  simp only [logMass, logSize, pow_zero, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one, one_mul, neg_one_mul]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))) (abs_nonneg _)

theorem kTail_ibp (hu : 0 < u) :
    (∫ x in Ioi u, kTail u x) = besselK (u^2:ℝ) +
      (Real.log u:ℂ) * Complex.exp (-2 * u) := by
  have hi : IntegrableOn (kCore 1 (u^2:ℝ)) (Ioi 0) :=
    kCore_int 1 (by rw [Complex.ofReal_re]; positivity)
  have hu' := hi.mono_set (Ioi_subset_Ioi hu.le)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx => kTail_deriv u (hu.trans_le hx)) (hu'.sub (kTail_int hu)) (kTail_top u)
  rw [integral_sub hu' (kTail_int hu), ← besselK_half hu, zero_sub] at he
  have h₀ : kCore 0 (u^2:ℝ) u = Complex.exp (-2 * u) := by
    rw [kCore, pow_zero, div_one, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
    congr 1
    ring
  rw [h₀] at he
  linear_combination -he

end MirrorPeriods.Sunset