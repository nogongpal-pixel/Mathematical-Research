module

public import MirrorPeriods.SunsetExtra.ReflectionData
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Arcsine integral and a rotation identity for a planar cap
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Real Set MeasureTheory
open scoped Topology

def arcWeight (s t : ℝ) : ℝ := (√(s - t^2))⁻¹

variable {r s t : ℝ}

theorem arcWeight_nonneg (s t : ℝ) : 0 ≤ arcWeight s t :=
  inv_nonneg.mpr (sqrt_nonneg _)

theorem arcWeight_zero (ht : s ≤ t^2) : arcWeight s t = 0 := by
  rw [arcWeight,sqrt_eq_zero_of_nonpos (sub_nonpos.mpr ht),inv_zero]

theorem scaled_sine_image (hr : 0 < r) :
    (fun x => r * sin x) '' Icc (-(π / 2)) (π / 2) = Icc (-r) r := by
  ext t
  constructor
  · rintro ⟨x,_,rfl⟩
    have hs := sin_mem_Icc x
    simpa using And.intro (mul_le_mul_of_nonneg_left hs.1 hr.le)
      (mul_le_mul_of_nonneg_left hs.2 hr.le)
  · intro ht
    have hh : t / r ∈ Icc (-1:ℝ) 1 := by
      simpa [mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr] using ht
    obtain ⟨x,hx,he⟩ := surjOn_sin hh
    exact ⟨x,hx,by simp only [he,mul_div_cancel₀ _ hr.ne']⟩

theorem arc_substitution (hr : 0 < r) (hs : s ≤ r^2) :
    (∫ t, arcWeight s t) =
      ∫ x in Ioo (-(π / 2)) (π / 2), (r * cos x) * arcWeight s (r * sin x) := by
  have hz (t : ℝ) (ht : t ∉ Icc (-r) r) : arcWeight s t = 0 := by
    apply arcWeight_zero
    apply hs.trans
    rw [← sq_abs t]
    apply pow_le_pow_left₀ hr.le
    exact le_of_not_ge fun h => ht (abs_le.mp h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← scaled_sine_image hr]
  have hd (x) (hx : x ∈ Icc (-(π / 2)) (π / 2)) :
      HasDerivWithinAt (fun x => r * sin x) (r * cos x) (Icc (-(π / 2)) (π / 2)) x :=
    ((hasDerivAt_sin x).const_mul r).hasDerivWithinAt
  have hi : InjOn (fun x => r * sin x) (Icc (-(π / 2)) (π / 2)) :=
    fun _ hx _ hy he => injOn_sin hx hy (mul_left_cancel₀ hr.ne' he)
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hi,integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [abs_of_pos (mul_pos hr (cos_pos_of_mem_Ioo hx)),smul_eq_mul]

theorem sin_sq_sub (r x : ℝ) : r^2 - (r * sin x)^2 = (r * cos x)^2 := by
  linear_combination -r^2 * sin_sq_add_cos_sq x

theorem arc_integral_pos (hs : 0 < s) : (∫ t, arcWeight s t) = π := by
  have hr := sqrt_pos.mpr hs
  rw [arc_substitution hr (sq_sqrt hs.le).symm.le]
  have he : (∫ x in Ioo (-(π / 2)) (π / 2), √s * cos x * arcWeight s (√s * sin x)) =
      ∫ _x in Ioo (-(π / 2)) (π / 2), (1:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hp := mul_pos hr (cos_pos_of_mem_Ioo hx)
    have hh : s - (√s * sin x)^2 = (√s * cos x)^2 := by
      simpa only [sq_sqrt hs.le] using sin_sq_sub (√s) x
    simp only [arcWeight,hh,sqrt_sq hp.le,mul_inv_cancel₀ hp.ne']
  rw [he,setIntegral_const,volume_real_Ioo,smul_eq_mul,mul_one]
  simp only [show π/2 - -(π/2) = π by ring,max_eq_left pi_pos.le]

theorem arc_zero (hs : s ≤ 0) : arcWeight s = 0 :=
  funext fun t => arcWeight_zero (hs.trans (sq_nonneg t))

theorem arc_integrable (s : ℝ) : Integrable (arcWeight s) := by
  by_cases hs : 0 < s
  · have h := arc_integral_pos hs
    by_contra hi
    rw [integral_undef hi] at h
    exact pi_pos.ne h
  · rw [arc_zero (not_lt.mp hs)]
    exact integrable_zero _ _ _

theorem arc_integral (s : ℝ) : (∫ t, arcWeight s t) = if 0 < s then π else 0 := by
  split
  · exact arc_integral_pos ‹_›
  · simp [arc_zero (not_lt.mp ‹¬0 < s›)]

end MirrorPeriods.Sunset
