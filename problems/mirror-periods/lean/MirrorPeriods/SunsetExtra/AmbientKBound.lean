module

public import MirrorPeriods.SunsetExtra.AmbientLogs

/-!
# The decaying Bessel kernel and its positive-axis integral bounds
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped Real


def kCore (j : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(x:ℂ) - z/x) / (x:ℂ)^j

def kIntegral (j : ℕ) (z : ℂ) := ∫ x, kCore j z x ∂posAxis

def besselK (z : ℂ) := kIntegral 1 z / 2

variable {a p x : ℝ} {z : ℂ}

theorem kCore_norm (j : ℕ) (z : ℂ) (hx : 0 < x) :
    ‖kCore j z x‖ = Real.exp (-x-z.re/x) / x^j := by
  simp [kCore, Complex.norm_exp, Complex.div_ofReal_re, abs_of_pos hx]

theorem exp_reciprocal_le (ha : 0 < a) (hp : 0 < p) (hx : 0 < x) :
    Real.exp (-(a/x)) ≤ (p/a)^p * x^p := by
  rw [← Real.mul_rpow (by positivity) hx.le, Real.rpow_def_of_pos (by positivity),
    Real.exp_le_exp]
  have h := Real.log_le_sub_one_of_pos (show 0 < (p/a*x)⁻¹ by positivity)
  rw [Real.log_inv, show (p/a*x)⁻¹ = (a/x)/p by field_simp] at h
  have ht := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul, div_mul_cancel₀ _ hp.ne'] at ht
  linarith

theorem kCore_bound (j : ℕ) (ha : 0 < a) (hp : 0 < p)
    (hz : a ≤ z.re) (hx : 0 < x) :
    ‖kCore j z x‖ ≤ (p/a)^p * powerMass (p-j) 1 x := by
  rw [kCore_norm j z hx, sub_eq_add_neg, Real.exp_add, powerMass, neg_one_mul,
    Real.rpow_sub_natCast hx.ne']
  have hl := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hz hx.le))).trans
        (exp_reciprocal_le ha hp hx)) (Real.exp_pos (-x)).le)
    (pow_nonneg hx.le j)
  exact hl.trans_eq (by ring)

@[fun_prop] theorem kCore_meas (j : ℕ) (z : ℂ) :
    Measurable (kCore j z) := by
  unfold kCore
  fun_prop

theorem kCore_int (j : ℕ) (hz : 0 < z.re) : Integrable (kCore j z) posAxis := by
  have hp : 0 < (j:ℝ)+1 := by positivity
  refine ((powerMass_int (q := (j:ℝ)+1-j) (by linarith) zero_lt_one).const_mul
    ((((j:ℝ)+1)/z.re)^((j:ℝ)+1))).mono' (kCore_meas _ _).aestronglyMeasurable ?_
  exact ae_posAxis.mono fun _ hx => kCore_bound j hz hp le_rfl hx

def kConst (p : ℝ) := (∫ x, powerMass (p-1) 1 x ∂posAxis) / 2

theorem kConst_nonneg (p : ℝ) : 0 ≤ kConst p := by
  refine div_nonneg (integral_nonneg_of_ae ?_) (by norm_num)
  filter_upwards [ae_posAxis] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le

theorem besselK_bound (ha : 0 < a) (hp : 0 < p) (hz : a ≤ z.re) :
    ‖besselK z‖ ≤ (p/a)^p * kConst p := by
  have hi := powerMass_int (q := p-(↑(1:ℕ):ℝ)) (by norm_num; linarith) zero_lt_one
  have hb := norm_integral_le_of_norm_le (hi.const_mul ((p/a)^p))
    (ae_posAxis.mono fun _ hx => kCore_bound 1 ha hp hz hx)
  rw [Nat.cast_one, integral_const_mul] at hb
  rw [besselK, kIntegral, norm_div, Complex.norm_ofNat, kConst, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (by norm_num)

theorem kCore_top (hz : 0 < z.re) : Tendsto (kCore 0 z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [kCore_norm 0 z ht, pow_zero, div_one]
  exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

theorem kCore_zero (hz : 0 < z.re) : Tendsto (kCore 0 z) (𝓝[>] 0) (𝓝 0) := by
  have ht := (powerMass_zero (show 0 < (1:ℝ) - (↑(0:ℕ):ℝ) by norm_num) 1).const_mul
    ((1/z.re)^(1:ℝ))
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact kCore_bound 0 hz zero_lt_one le_rfl ht'

end MirrorPeriods.Sunset