import LadderBox.Observables
import LadderBox.DoubleBoundary

/-! # The logarithmic moment of the one-gap response -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set Filter Scalar
open scoped Topology
local notation "C" => Icc (0 : ℝ) 1

private theorem log_sq_cont : ContinuousOn (fun t : ℝ => log t ^ 2 * t) C := by
  refine ((Double.log_rpow_cont (x := 1) (show (0 : ℝ) < 1/2 by norm_num)).pow 2).congr ?_
  intro t ht
  norm_num [mul_pow, ← Real.rpow_mul_natCast ht.1]

private lemma I_le {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : I t ≤ (2 - log t) * t := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le (integrable_I ht.1)
    ((intervalIntegrable_const (c := (1 : ℝ))).sub intervalIntegral.intervalIntegrable_log')
    (fun _ hu => kernel_le hu.1 (lt_of_lt_of_le hu.2 ht.2))
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_log', integral_log_from_zero, intervalIntegral.integral_const,
    smul_eq_mul] at h
  exact h.trans_eq (by ring)

private theorem I_log_cont : ContinuousOn (fun t => I t * -log t) C := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hp
  · have hc := log_sq_cont.sub (continuousOn_const (c := (2 : ℝ)).mul continuous_mul_log.continuousOn)
    have he : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
    have h0 : Tendsto (fun y => log y ^ 2 * y - 2 * (y * log y)) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using (hc 0 ht).mono_of_mem_nhdsWithin
        (show C ∈ 𝓝[>] (0 : ℝ) from mem_of_superset he Ioc_subset_Icc_self)
    refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    simp only [ContinuousWithinAt, log_zero, neg_zero, mul_zero]
    exact squeeze_zero'
      (he.mono fun y hy => mul_nonneg (I_nonneg hy.1) (neg_nonneg.mpr (log_nonpos hy.1.le hy.2)))
      (he.mono fun y hy => (mul_le_mul_of_nonneg_right (I_le hy)
        (neg_nonneg.mpr (log_nonpos hy.1.le hy.2))).trans_eq (by ring)) h0
  · exact ((deriv_I hp).continuousAt.mul (continuousAt_log hp.ne').neg).continuousWithinAt

private def prim (t : ℝ) := T t + I t * -log t
private def dprim (t : ℝ) := -(log t * f t / t)

private theorem prim_der {t : ℝ} (ht : 0 < t) : HasDerivAt prim (dprim t) t := by
  convert (deriv_T ht).add ((deriv_I ht).mul (hasDerivAt_log ht.ne').neg) using 1
  simp only [Pi.neg_apply, dprim]
  ring

private theorem prim_cont {x : ℝ} (_hx : 0 < x) : ContinuousOn prim (Icc 0 x) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hp
  · have hh : ContinuousOn prim C :=
      (show ContinuousOn T C by
        simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval'
          (integrable_T zero_lt_one) left_mem_uIcc).add I_log_cont
    exact (hh 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio 1, Iio_mem_nhds zero_lt_one, fun _ h => ⟨h.2.1, le_of_lt h.1⟩⟩)
  · exact (prim_der hp).continuousAt.continuousWithinAt

private theorem dprim_int (x : ℝ) (hx : 0 < x) : IntervalIntegrable dprim volume 0 x := by
  apply IntervalIntegrable.trans (b := 1)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg (prim_cont zero_lt_one)
        (fun _ ht => prim_der ht.1) fun t ht =>
          neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (log_nonpos ht.1.le ht.2.le)
              (f_nonneg ht.1)) ht.1.le))
  · have hc : ContinuousOn dprim (Ioi 0) := by
      have he : dprim = fun t => -(log t * (f t / t)) := by
        funext t
        rw [dprim, mul_div_assoc]
      rw [he]
      exact ((continuousOn_log.mono fun _ h => ne_of_gt h).mul continuous_kernel).neg
    exact (hc.mono fun _ ht => lt_of_lt_of_le (lt_min zero_lt_one hx) ht.1).intervalIntegrable

theorem log_f_integral {x : ℝ} (hx : 0 < x) :
    Integrable (fun s => log (x*s) * f (x*s) / s) unit ∧
    (∫ s, log (x*s) * f (x*s) / s ∂unit) = log x * I x - T x := by
  have hc := dprim_int x hx
  have hi : IntervalIntegrable (fun t => dprim (x*t)) volume 0 1 := by
    simpa only [zero_div, div_self hx.ne'] using hc.comp_mul_left (c := x)
  have he : (fun s => log (x*s) * f (x*s) / s) = fun s => -(x * dprim (x*s)) := by
    funext s
    simp only [dprim, div_mul_eq_div_div, mul_neg, neg_neg]
    field_simp
  rw [he]
  refine ⟨((hi.const_mul x).neg.1.mono_set Ioo_subset_Ioc_self), ?_⟩
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) dprim x
  rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul] at h
  rw [unit, integral_neg, h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le (prim_cont hx)
      (fun _ ht => prim_der ht.1) hc]
  simp only [prim, show T 0 = 0 by simp [T], log_zero]
  ring

end LadderBox.Obs
end
