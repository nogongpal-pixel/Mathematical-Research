import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace LadderBox.Scalar

/-- Expectation of the logarithm against the ratio density. -/
def f (t : ℝ) := ∫ r in Ioi (0 : ℝ), log (1 + t * r) / (1 + r) ^ 2

def I (x : ℝ) := ∫ t in (0 : ℝ)..x, f t / t

def T (x : ℝ) := ∫ t in (0 : ℝ)..x, I t / t

private def P (t r : ℝ) :=
  t / (t - 1) * log ((1 + t * r) / (1 + r)) - log (1 + t * r) / (1 + r)

private theorem deriv_P {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) :
    HasDerivAt (P t) (log (1 + t * r) / (1 + r) ^ 2) r := by
  have hr' : 0 ≤ r := hr
  have hu : HasDerivAt (fun x => 1 + t * x) t r := by
    simpa using ((hasDerivAt_id' r).const_mul t).const_add 1
  have hv := (hasDerivAt_id' r).const_add (1 : ℝ)
  convert (((hu.div hv (by positivity)).log (by simp only [Pi.div_apply]; positivity)).const_mul
    (t / (t - 1))).sub ((hu.log (by positivity)).div hv (by positivity)) using 1
  simp only [Pi.div_apply]
  field_simp [sub_ne_zero.mpr h1]
  ring

private def P₁ (r : ℝ) := -(1 + log (1 + r)) / (1 + r)

private theorem deriv_P₁ (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) :
    HasDerivAt P₁ (log (1 + 1 * r) / (1 + r) ^ 2) r := by
  have hr' : 0 ≤ r := hr
  have hv := (hasDerivAt_id' r).const_add (1 : ℝ)
  convert (((hv.log (by positivity)).const_add 1).neg.div hv (by positivity)) using 1
  simp only [Pi.neg_apply, one_mul]
  field_simp
  ring

private theorem inv_tendsto :
    Tendsto (fun r : ℝ => (1 + r)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)

private theorem ratio_tendsto (t : ℝ) :
    Tendsto (fun r : ℝ => (1 + t * r) / (1 + r)) atTop (𝓝 t) := by
  have h := (inv_tendsto.const_mul (1 - t)).const_add t
  simp only [mul_zero, add_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => ?_)
  field_simp
  ring

private theorem log_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => log (1 + t * r) / (1 + r)) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => log (1 + t * r) / (1 + t * r)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop ht))
  refine (show Tendsto _ _ (𝓝 (0 : ℝ)) from (zero_mul t) ▸ (h.mul (ratio_tendsto t))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => ?_)
  field_simp

private theorem primitive {t : ℝ} (ht : 0 < t) :
    ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ r ∈ Ici (0 : ℝ), HasDerivAt G (log (1 + t * r) / (1 + r) ^ 2) r) ∧
      Tendsto G atTop (𝓝 L) ∧ L - G 0 = if t = 1 then 1 else t * log t / (t - 1) := by
  by_cases h : t = 1
  · subst t
    refine ⟨P₁, 0, deriv_P₁, ?_, by simp [P₁]⟩
    unfold P₁
    simpa [neg_div, add_div, one_div] using (inv_tendsto.add (log_tendsto ht)).neg
  · refine ⟨P t, t / (t - 1) * log t, deriv_P ht h, ?_, ?_⟩
    · simpa only [sub_zero] using
        (((ratio_tendsto t).log ht.ne').const_mul (t / (t - 1))).sub (log_tendsto ht)
    · simp [P, h, div_mul_eq_mul_div]

private theorem kernel_nonneg {t : ℝ} (ht : 0 < t) (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
    0 ≤ log (1 + t * r) / (1 + r) ^ 2 :=
  div_nonneg (log_nonneg (le_add_of_nonneg_right (mul_nonneg ht.le (le_of_lt hr)))) (sq_nonneg _)

theorem integrable_ratio {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => log (1 + t * r) / (1 + r) ^ 2) (Ioi (0 : ℝ)) := by
  obtain ⟨G, L, hG, hL, _⟩ := primitive ht
  exact integrableOn_Ioi_deriv_of_nonneg' hG (kernel_nonneg ht) hL

theorem f_eq {t : ℝ} (ht : 0 < t) :
    f t = if t = 1 then 1 else t * log t / (t - 1) := by
  obtain ⟨G, L, hG, hL, hv⟩ := primitive ht
  exact (integral_Ioi_of_hasDerivAt_of_nonneg' hG (kernel_nonneg ht) hL).trans hv

theorem f_sub_inv {x : ℝ} (hx : 0 < x) : f x - f x⁻¹ = log x := by
  by_cases h : x = 1
  · simp [h]
  · rw [f_eq hx, f_eq (inv_pos.mpr hx), if_neg h, if_neg (mt inv_eq_one.mp h), log_inv]
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
    ring

theorem continuous_kernel : ContinuousOn (fun t => f t / t) (Ioi 0) := by
  have hd : ContinuousOn (dslope log (1 : ℝ)) (Ioi 0) :=
    (continuousOn_dslope (Ioi_mem_nhds zero_lt_one)).mpr
      ⟨fun x hx => (continuousAt_log (ne_of_gt hx)).continuousWithinAt,
        (hasDerivAt_log one_ne_zero).differentiableAt⟩
  refine hd.congr fun t (ht : 0 < t) => ?_
  by_cases h : t = 1 <;> simp [f_eq ht, f_eq zero_lt_one, h, deriv_log,
    dslope_of_ne, slope_def_field]
  field_simp

private theorem bounded_by_log {g : ℝ → ℝ} (c : ℝ) (hg : ContinuousOn g (Ioi 0))
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ ≤ c - log t) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable g volume 0 x := by
  apply IntervalIntegrable.trans (b := 1)
  · refine ((intervalIntegrable_const (c := c)).sub intervalIntegral.intervalIntegrable_log').mono_fun'
      ?_ ?_
    all_goals rw [uIoc_of_le zero_le_one]
    · exact (hg.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · exact (ae_restrict_mem measurableSet_Ioc).mono hb
  · exact (hg.mono fun _ ht => lt_of_lt_of_le (lt_min zero_lt_one hx) ht.1).intervalIntegrable

theorem f_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ f t :=
  setIntegral_nonneg measurableSet_Ioi (kernel_nonneg ht)

theorem kernel_le {t : ℝ} (ht : 0 < t) (hu : t < 1) : f t / t ≤ 1 - log t := by
  rw [f_eq ht, if_neg hu.ne, div_right_comm, mul_div_cancel_left₀ _ ht.ne',
    div_le_iff_of_neg (sub_neg.mpr hu)]
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr ht)) ht.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ ht.ne'] at h
  linarith

theorem integrable_I {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t => f t / t) volume 0 x := by
  refine bounded_by_log 1 continuous_kernel (fun t ht => ?_) hx
  rw [Real.norm_of_nonneg (div_nonneg (f_nonneg ht.1) ht.1.le)]
  exact ht.2.eq_or_lt.elim (fun h => by simp [h, f_eq zero_lt_one]) (kernel_le ht.1)

theorem deriv_I {x : ℝ} (hx : 0 < x) : HasDerivAt I (f x / x) x :=
  intervalIntegral.integral_hasDerivAt_right (integrable_I hx)
    (continuous_kernel.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (continuous_kernel.continuousAt (Ioi_mem_nhds hx))

theorem continuous_I : ContinuousOn (fun t => I t / t) (Ioi 0) :=
  (show ContinuousOn I (Ioi 0) from fun _ hx => (deriv_I hx).continuousAt.continuousWithinAt).div
    continuousOn_id (fun _ hx => ne_of_gt hx)

theorem I_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ I x := by
  refine intervalIntegral.integral_nonneg hx.le fun t ht => ?_
  exact ht.1.eq_or_lt.elim (fun h => by simp [← h]) (fun h => div_nonneg (f_nonneg h) h.le)

theorem integrable_T {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t => I t / t) volume 0 x := by
  refine bounded_by_log 2 continuous_I (fun t ht => ?_) hx
  rw [Real.norm_of_nonneg (div_nonneg (I_nonneg ht.1) ht.1.le), div_le_iff₀ ht.1]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le (integrable_I ht.1)
    ((intervalIntegrable_const (c := (1 : ℝ))).sub intervalIntegral.intervalIntegrable_log')
    (fun _ hu => kernel_le hu.1 (lt_of_lt_of_le hu.2 ht.2))
  rw [intervalIntegral.integral_sub (intervalIntegrable_const)
    intervalIntegral.intervalIntegrable_log', integral_log_from_zero, intervalIntegral.integral_const,
    smul_eq_mul] at h
  exact h.trans_eq (by ring)

theorem deriv_T {x : ℝ} (hx : 0 < x) : HasDerivAt T (I x / x) x :=
  intervalIntegral.integral_hasDerivAt_right (integrable_T hx)
    (continuous_I.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (continuous_I.continuousAt (Ioi_mem_nhds hx))

private theorem const_pos {g : ℝ → ℝ} (h : ∀ x : ℝ, 0 < x → HasDerivAt g 0 x)
    {x : ℝ} (hx : 0 < x) : g x = g 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hx (show (0 : ℝ) < 1 from zero_lt_one)

private theorem deriv_pair {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => I t + I t⁻¹) (log x / x) x := by
  convert (deriv_I hx).add ((deriv_I (inv_pos.mpr hx)).comp x (hasDerivAt_inv hx.ne')) using 1
  rw [← f_sub_inv hx]
  field_simp
  ring

/-- Inversion for the first logarithmic primitive, with its value at one
left as a definite integral. -/
theorem I_inversion {x : ℝ} (hx : 0 < x) :
    I x + I x⁻¹ = 2 * I 1 + log x ^ 2 / 2 := by
  have h (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u => I u + I u⁻¹ - log u ^ 2 / 2) 0 t := by
    convert (deriv_pair ht).sub (((hasDerivAt_log ht.ne').pow 2).div_const 2) using 1
    ring
  simpa [sub_eq_iff_eq_add, two_mul] using const_pos h hx

theorem T_inversion {x : ℝ} (hx : 0 < x) :
    T x - T x⁻¹ - log x * (I x + I x⁻¹) = -(log x ^ 3) / 3 := by
  have h (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u => T u - T u⁻¹ - log u * (I u + I u⁻¹) + log u ^ 3 / 3) 0 t := by
    have hd := hasDerivAt_log ht.ne'
    have hi := (deriv_T (inv_pos.mpr ht)).comp t (hasDerivAt_inv ht.ne')
    convert (((deriv_T ht).sub hi).sub (hd.mul (deriv_pair ht))).add
      ((hd.pow 3).div_const 3) using 1
    field_simp
    ring
  simpa [neg_div, eq_neg_iff_add_eq_zero] using const_pos h hx

/-- Real dilogarithm on the branch used in Section 4. -/
def Li₂ (y : ℝ) := -(∫ u in (0 : ℝ)..y, log (1 - u) / u)

private theorem reflected {x : ℝ} (hx : 0 ≤ x) : Li₂ (1 - x) = ∫ t in x..1, f t / t := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - x) (fun t => f t / t) 1
  rw [sub_sub_cancel, sub_zero] at h
  rw [Li₂, ← h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ((show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by simp [ae_iff]).mono fun t ht hu => ?_)
  have hle : t ≤ 1 := hu.2.trans (max_le zero_le_one (sub_le_self _ hx))
  obtain rfl | hlt := hle.eq_or_lt
  · simp
  · rw [f_eq (sub_pos.mpr hlt), if_neg (fun h => ht (by linarith)),
      div_right_comm, mul_div_cancel_left₀ _ (sub_pos.mpr hlt).ne',
      show 1 - t - 1 = -t by ring, div_neg]

theorem I_one_eq : I 1 = Li₂ 1 := by
  simpa [I] using (reflected (x := 0) le_rfl).symm

theorem I_eq {x : ℝ} (hx : 0 < x) : I x = Li₂ 1 - Li₂ (1 - x) := by
  rw [eq_sub_iff_add_eq, ← I_one_eq, reflected hx.le]
  exact intervalIntegral.integral_add_adjacent_intervals (integrable_I hx)
    ((integrable_I hx).symm.trans (integrable_I zero_lt_one))

/-- The dilogarithm identity used across the double boundary. -/
theorem Li₂_inversion {x : ℝ} (hx : 0 < x) :
    Li₂ (1 - x) + Li₂ (1 - x⁻¹) = -(log x ^ 2) / 2 := by
  have h := I_inversion hx
  rw [I_eq hx, I_eq (inv_pos.mpr hx), I_one_eq] at h
  linarith

end LadderBox.Scalar
end
