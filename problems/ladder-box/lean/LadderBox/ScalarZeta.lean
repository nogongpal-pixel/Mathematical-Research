import LadderBox.Scalar
import LadderBox.Gamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace LadderBox.Scalar

private def F (n : ℕ) (a t : ℝ) := t ^ n * (a - log t)

private theorem eval_F (n : ℕ) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..x, F n a t) =
    x ^ (n + 1) * (a + 1 / (n + 1) - log x) / (n + 1) := by
  let P (t : ℝ) := t ^ (n + 1) * (a + 1 / (n + 1) - log t) / (n + 1)
  have hc : Continuous P := by
    simp only [P, pow_succ, mul_assoc, mul_sub]
    exact ((show Continuous (fun t : ℝ => t ^ n * (t * (a + 1 / (n + 1)))) by fun_prop).sub
      ((continuous_id.pow n).mul continuous_mul_log)).div_const _
  have hi : IntervalIntegrable (F n a) volume 0 x :=
    ((intervalIntegrable_const (c := a)).sub intervalIntegral.intervalIntegrable_log').continuousOn_mul
      (continuous_id.pow n).continuousOn
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hc.continuousOn
    (fun t ht => ?_) hi).trans (by simp [P])
  convert ((hasDerivAt_pow (n + 1) t).mul
    ((hasDerivAt_log ht.1.ne').const_sub (a + 1 / (n + 1)))).div_const (n + 1) using 1
  simp only [F, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  field_simp [ht.1.ne']
  ring

private theorem integrate_series {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hi : IntervalIntegrable g volume 0 x)
    (hc : ∀ n, ContinuousOn (u n) (Ioo 0 x))
    (hn : ∀ n, ∀ t ∈ Ioo 0 x, 0 ≤ u n t)
    (hs : ∀ t ∈ Ioo 0 x, HasSum (fun n => u n t) (g t)) :
    HasSum (fun n => ∫ t in (0 : ℝ)..x, u n t) (∫ t in (0 : ℝ)..x, g t) := by
  have he := (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := x))).mono hs
  simp only [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.hasSum_integral_of_dominated_convergence u
    (fun n => (hc n).aestronglyMeasurable measurableSet_Ioo)
    (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
      (Real.norm_of_nonneg (hn n t ht)).le)
    (he.mono fun _ h => h.summable) ?_ he
  exact (hi.1.mono_set Ioo_subset_Ioc_self).integrable.congr (he.mono fun _ h => h.tsum_eq.symm)

private theorem series_I {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..x, F n 0 t) (I x) := by
  refine integrate_series (u := fun n => F n 0) hx (integrable_I hx)
    (fun n => fun t ht => ((continuousAt_id.pow n).mul
      (continuousAt_const.sub (continuousAt_log ht.1.ne'))).continuousWithinAt)
    (fun n t ht => mul_nonneg (pow_nonneg ht.1.le n)
      (sub_nonneg.mpr (log_nonpos ht.1.le (ht.2.le.trans hx1)))) (fun t ht => ?_)
  have ht1 := ht.2.trans_le hx1
  convert (hasSum_geometric_of_lt_one ht.1.le ht1).mul_right (0 - log t) using 1
  rw [f_eq ht.1, if_neg ht1.ne, div_right_comm, mul_div_cancel_left₀ _ ht.1.ne',
    ← neg_sub 1 t, div_neg, zero_sub, mul_neg, mul_comm, div_eq_mul_inv]

private theorem from_series {k : ℕ} (hk : k ≠ 0) {c v : ℝ}
    (h : HasSum (fun n : ℕ => c * (1 / (n + 1 : ℝ) ^ k)) v) : v = c * Sector.zetaNat k := by
  have hh : HasSum (fun n : ℕ => c * (1 / (n : ℝ) ^ k)) v := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [zero_pow hk] using h
  simpa only [Sector.zetaNat, tsum_mul_left] using hh.tsum_eq.symm

theorem I_one_zeta : I 1 = Sector.zetaNat 2 := by
  refine Eq.trans (from_series (c := 1) (k := 2) (by decide) ?_) (one_mul _)
  simpa [eval_F _ _ zero_lt_one, div_div, sq] using series_I zero_lt_one le_rfl

private theorem series_T :
    HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..1, F n (1 / (n + 1)) t / (n + 1)) (T 1) := by
  refine integrate_series (u := fun n t => F n (1 / (n + 1)) t / (n + 1)) zero_lt_one
    (integrable_T zero_lt_one)
    (fun n => fun t ht => (((continuousAt_id.pow n).mul
      (continuousAt_const.sub (continuousAt_log ht.1.ne'))).div_const _).continuousWithinAt)
    (fun n t ht => div_nonneg (mul_nonneg (pow_nonneg ht.1.le n)
      (sub_nonneg.mpr ((log_nonpos ht.1.le ht.2.le).trans (by positivity)))) (by positivity))
    (fun t ht => ?_)
  convert (series_I ht.1 ht.2.le).div_const t using 1
  funext i
  rw [eval_F i 0 ht.1, zero_add, pow_succ, div_right_comm, mul_right_comm,
    mul_div_cancel_right₀ _ ht.1.ne']
  rfl

theorem T_one_zeta : T 1 = 2 * Sector.zetaNat 3 := by
  refine from_series (by decide) ?_
  convert series_T using 1
  funext n
  rw [intervalIntegral.integral_div, eval_F _ _ zero_lt_one, one_pow, log_one]
  field_simp
  ring

theorem Li₂_one_zeta : Li₂ 1 = Sector.zetaNat 2 :=
  I_one_eq.symm.trans I_one_zeta

theorem I_inversion_zeta {x : ℝ} (hx : 0 < x) :
    I x + I x⁻¹ = 2 * Sector.zetaNat 2 + log x ^ 2 / 2 := by
  rw [I_inversion hx, I_one_zeta]

theorem I_eq_zeta_sub_Li₂ {x : ℝ} (hx : 0 < x) :
    I x = Sector.zetaNat 2 - Li₂ (1 - x) := by
  rw [I_eq hx, Li₂_one_zeta]

end LadderBox.Scalar
end
