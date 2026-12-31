module

public import MirrorPeriods.SunsetExtra.ReflectionArc
public import MirrorPeriods.Sunset.CircleLog

/-!
# A planar cap recovered by averaging its axial coordinate
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set Real
open scoped Topology

def capWeight (a c : ℝ) : ℝ := if a < c then c * (√(c^2-a^2))⁻¹ else 0

variable {a r c : ℝ}

@[fun_prop] theorem measurable_capWeight (a : ℝ) : Measurable (capWeight a) := by
  unfold capWeight
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem capWeight_nonneg (ha : 0 < a) (c : ℝ) : 0 ≤ capWeight a c := by
  unfold capWeight
  split
  · exact mul_nonneg (ha.trans ‹a < c›).le (inv_nonneg.mpr (sqrt_nonneg _))
  exact le_rfl

theorem capWeight_vanish (h : c ≤ a) : capWeight a c = 0 :=
  ite_eq_right (not_lt.mpr h)

theorem capWeight_eq (hc : 0 ≤ c) :
    capWeight a c = c * (√(c^2 - a^2))⁻¹ := by
  unfold capWeight
  split
  · rfl
  rw [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr
    (pow_le_pow_left₀ hc (le_of_not_gt ‹¬a < c›) 2)),inv_zero,mul_zero]

theorem cap_restrict {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {s t : Set X} {f : X → E}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf : ∀ x ∈ t, x ∉ s → f x = 0) :
    (∫ x in t, f x ∂μ) = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator hs,← integral_indicator ht]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx,indicator_of_mem (hst hx)]
  rw [indicator_of_notMem hx]
  by_cases h : x ∈ t
  · rw [indicator_of_mem h,hf x h hx]
  rw [indicator_of_notMem h]

theorem cap_cut (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Ioc (-π) π, capWeight a (r * cos x)) =
      ∫ x in Ioo (-(π/2)) (π/2), capWeight a (r * cos x) := by
  apply cap_restrict measurableSet_Ioo measurableSet_Ioc
  · exact Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by linarith [pi_pos]) (by linarith [pi_pos]))
  intro x hx h
  apply capWeight_vanish
  apply le_trans _ ha.le
  apply mul_nonpos_of_nonneg_of_nonpos hr
  rw [← cos_abs]
  apply cos_nonpos_of_pi_div_two_le_of_le
  · exact le_of_not_gt fun hh => h (abs_lt.mp hh)
  exact (abs_le.mpr ⟨hx.1.le,hx.2⟩).trans (le_add_of_nonneg_right (half_pos pi_pos).le)

theorem cap_integral (ha : 0 < a) (hr : 0 < r) :
    (∫ x in Ioc (-π) π, capWeight a (r * cos x)) = if a < r then π else 0 := by
  rw [cap_cut ha hr.le]
  have he : (∫ x in Ioo (-(π/2)) (π/2), capWeight a (r*cos x)) =
      ∫ t, arcWeight (r^2 - a^2) t := by
    rw [arc_substitution hr (sub_le_self _ (sq_nonneg a))]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hc := (mul_pos hr (cos_pos_of_mem_Ioo hx)).le
    simp only [capWeight_eq hc,arcWeight,sub_right_comm (r^2) (a^2),sin_sq_sub]
  simp only [he,arc_integral,sub_pos,sq_lt_sq₀ ha.le hr.le]

theorem reflect_step_mk (s : ℝ) :
    step (s : Phase) = Complex.exp (↑(2 * π * s) * Complex.I) := by
  simp [step_mk,circleMap]

theorem phase_re (s : ℝ) : (step (s:Phase)).re = cos (2 * π * s) := by
  rw [reflect_step_mk,Complex.exp_ofReal_mul_I_re]

theorem phase_polar (v : ℂ) :
    ∃ t : Phase, v = (‖v‖:ℂ) * step t := by
  refine ⟨((v.arg / (2 * π) : ℝ) : Phase),?_⟩
  rw [reflect_step_mk,mul_div_cancel₀ _ two_pi_pos.ne',Complex.norm_mul_exp_arg_mul_I]

theorem cap_phase_integral (ha : 0 < a) (hr : 0 < r) :
    (∫ t, capWeight a (r * (step t).re) ∂angular) = if a < r then 1/2 else 0 := by
  rw [← angular_volume,← UnitAddCircle.intervalIntegral_preimage (-1/2)]
  simp only [phase_re]
  rw [intervalIntegral.integral_comp_mul_left (fun x => capWeight a (r * cos x)) two_pi_pos.ne']
  rw [show 2 * π * (-1/2) = -π by ring, show 2 * π * (-1/2 + 1) = π by ring,
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le),cap_integral ha hr,smul_eq_mul]
  split
  · field_simp
  · simp

theorem phase_affine (v : ℂ) :
    ∃ u : Phase, ∀ t : Phase, (step t * v).re = ‖v‖ * (step (t + u)).re := by
  obtain ⟨u,hu⟩ := phase_polar v
  refine ⟨u,fun t => ?_⟩
  have he : step t * v = (‖v‖:ℂ) * step (t + u) := by
    rw [step_add,mul_left_comm,← hu]
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem cap_rotation_zero (v : ℂ) (h : ‖v‖ ≤ a) :
    (fun t => capWeight a (step t * v).re) = 0 := by
  funext t
  apply capWeight_vanish
  exact (Complex.re_le_norm _).trans (by rw [norm_mul,norm_step,one_mul]; exact h)

theorem cap_rotation (ha : 0 < a) (v : ℂ) :
    (∫ t, capWeight a (step t * v).re ∂angular) =
      if a < ‖v‖ then 1/2 else 0 := by
  by_cases h : a < ‖v‖
  · obtain ⟨u,hu⟩ := phase_affine v
    simp only [hu]
    rw [integral_add_right_eq_self (fun t => capWeight a (‖v‖ * (step t).re)),
      cap_phase_integral ha (ha.trans h)]
  rw [cap_rotation_zero v (le_of_not_gt h),ite_eq_right h]; simp

theorem cap_rotation_integrable (ha : 0 < a) (v : ℂ) :
    Integrable (fun t => capWeight a (step t * v).re) angular := by
  by_cases h : a < ‖v‖
  · by_contra hi
    have hh := cap_rotation ha v
    rw [integral_undef hi,ite_eq_left h] at hh
    norm_num at hh
  rw [cap_rotation_zero v (le_of_not_gt h)]; exact integrable_zero _ _ _

end MirrorPeriods.Sunset
