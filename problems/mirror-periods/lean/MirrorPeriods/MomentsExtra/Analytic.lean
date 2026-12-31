module

public import MirrorPeriods.MomentsExtra.Transform
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Analytic realization of the normalized mirror powers on the slit plane
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x f : α → ℝ} {g : α → ℂ} {z : ℂ}

theorem integral_positive [NeZero μ] (hf : Integrable f μ)
    (hp : ∀ᵐ a ∂μ, 0 < f a) : 0 < ∫ a, f a ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hf]
  refine lt_of_lt_of_le (Measure.measure_univ_pos.mpr (NeZero.ne μ)) (measure_mono_ae ?_)
  exact hp.mono fun _ hx _ => hx.ne'

theorem re_integral (hg : Integrable g μ) :
    (∫ a, g a ∂μ).re = ∫ a, (g a).re ∂μ := (integral_re hg).symm

theorem im_integral (hg : Integrable g μ) :
    (∫ a, g a ∂μ).im = ∫ a, (g a).im ∂μ := (integral_im hg).symm

theorem re_resolv_pos (hz : z.re < 1) {u : ℝ} (hu : u ∈ U) :
    0 < (resolv z u).re := by
  rw [resolv_re]
  refine div_pos (sub_pos.mpr ?_) (Complex.normSq_pos.mpr (slit_ne (Or.inl hz) hu))
  rcases hu.1.eq_or_lt with he | he
  · simp [← he]
  exact (mul_lt_mul_of_pos_right hz he).trans_le (by simpa using hu.2)

theorem im_resolv_sign (hz : z.im ≠ 0) {u : ℝ} (hu : u ∈ U) (hp : 0 < u) :
    0 < z.im * (resolv z u).im := by
  rw [resolv_im, ← mul_div_assoc, ← mul_assoc]
  exact div_pos (mul_pos (mul_self_pos.mpr hz) hp)
    (Complex.normSq_pos.mpr (slit_ne (Or.inr hz) hu))

theorem Axis.nonzero [NeZero μ] (hx : Axis x) (hf : Integrable f μ)
    (hp : ∀ᵐ a ∂μ, 0 < f a ∧ 0 < x a) (hz : z ∈ slit) :
    stieltjes μ x f z ≠ 0 := by
  have hi := hx.integrable hf hz
  rcases hz with hz | hz
  · suffices 0 < (stieltjes μ x f z).re by
      exact fun he => this.ne' (by rw [he, Complex.zero_re])
    rw [stieltjes, re_integral hi]
    refine integral_positive hi.re (hp.mono fun a ha => ?_)
    simpa only [RCLike.re_to_complex, Complex.re_ofReal_mul] using!
      mul_pos ha.1 (re_resolv_pos hz (hx.mem a))
  suffices 0 < z.im * (stieltjes μ x f z).im by
    exact fun he => this.ne' (by rw [he, Complex.zero_im, mul_zero])
  rw [stieltjes, im_integral hi, ← integral_const_mul]
  refine integral_positive (hi.im.const_mul _) (hp.mono fun a ha => ?_)
  simpa only [RCLike.im_to_complex, Complex.im_ofReal_mul, mul_left_comm] using!
    mul_pos ha.1 (im_resolv_sign hz (hx.mem a) ha.2)

def periodFn (s : List ℝ) := stieltjes volume logistic (termProfile (fullProfile s) 0)
def costFn (s : List ℝ) := stieltjes volume logistic (logTerm (fullProfile s) 0)
def logFn (s : List ℝ) (z : ℂ) := (listMean s : ℂ) - costFn s z / periodFn s z
def powerFn (s : List ℝ) (τ : ℝ) (z : ℂ) := Complex.exp (τ * logFn s z)
def qFn (s : List ℝ) (τ : ℝ) (z : ℂ) := z * powerFn s τ z

variable {s : List ℝ} {τ : ℝ}

theorem UnitParams.period_analytic (hs : UnitParams s) :
    AnalyticOnNhd ℂ (periodFn s) slit :=
  axis_logistic.analytic (hs.law.int 0)

theorem UnitParams.cost_analytic (hs : UnitParams s) :
    AnalyticOnNhd ℂ (costFn s) slit :=
  axis_logistic.analytic (hs.law.int_log 0)

theorem UnitParams.period_ne (hs : UnitParams s) (hz : z ∈ slit) : periodFn s z ≠ 0 :=
  axis_logistic.nonzero (hs.law.int 0)
    (ae_of_all _ fun x => ⟨hs.law.term_pos 0 x, (logistic_inside x).pos⟩) hz

theorem UnitParams.log_analytic (hs : UnitParams s) :
    AnalyticOnNhd ℂ (logFn s) slit :=
  fun _ hz => analyticAt_const.fun_sub
    ((hs.cost_analytic _ hz).fun_div (hs.period_analytic _ hz) (hs.period_ne hz))

theorem UnitParams.power_analytic (hs : UnitParams s) (τ : ℝ) :
    AnalyticOnNhd ℂ (powerFn s τ) slit :=
  fun _ hz => (analyticAt_const.fun_mul (hs.log_analytic _ hz)).cexp

theorem UnitParams.q_analytic (hs : UnitParams s) (τ : ℝ) :
    AnalyticOnNhd ℂ (qFn s τ) slit :=
  fun _ hz => analyticAt_id.fun_mul (hs.power_analytic τ _ hz)

theorem UnitParams.period_taylor (hs : UnitParams s) :
    taylorPS (periodFn s) = complexify (period s) := by
  refine PowerSeries.ext fun m => ?_
  rw [periodFn, axis_logistic.taylor_coeff (hs.law.int 0), coeff_complexify, period, coeff_mk]
  simpa only [termProfile, pow_zero, mul_one, total] using!
    congrArg Complex.ofReal (hs.law.moment m)

theorem UnitParams.cost_taylor (hs : UnitParams s) :
    taylorPS (costFn s) = complexify (C (listMean s) * period s - companion s) := by
  refine PowerSeries.ext fun m => ?_
  rw [costFn, axis_logistic.taylor_coeff (hs.law.int_log 0), coeff_complexify,
    map_sub, coeff_C_mul, period, coeff_mk, companion, coeff_mk]
  simpa only [logTerm, termProfile, pow_zero, mul_one, total, mul_assoc,
    mul_sub, mul_comm (prodAt poch s m) (listMean s)] using!
    congrArg Complex.ofReal (hs.law.log_moment m)

theorem UnitParams.log_taylor (hs : UnitParams s) :
    taylorPS (logFn s) = complexify (logMap s) := by
  have he : (fun z => logFn s z * periodFn s z) =ᶠ[𝓝 0]
      fun z => (listMean s : ℂ) * periodFn s z - costFn s z := by
    filter_upwards [slit_open.mem_nhds zero_mem_slit] with z hz
    rw [logFn, sub_mul, div_mul_cancel₀ _ (hs.period_ne hz)]
  have ht := taylor_congr he
  have hF := hs.period_analytic _ zero_mem_slit
  rw [taylor_mul (hs.log_analytic _ zero_mem_slit) hF,
    taylor_sub (analyticAt_const.fun_mul hF) (hs.cost_analytic _ zero_mem_slit),
    taylor_mul analyticAt_const hF, taylor_const, hs.period_taylor, hs.cost_taylor, map_sub,
    map_mul, complexify_C, sub_sub_cancel] at ht
  have h0 : constantCoeff (complexify (period s)) ≠ 0 := by simp
  exact (PowerSeries.eq_mul_inv_iff_mul_eq h0).mpr ht |>.trans
    ((PowerSeries.eq_mul_inv_iff_mul_eq h0).mpr
      (by rw [← map_mul, logMap_mul])).symm

theorem UnitParams.power_taylor (hs : UnitParams s) (τ : ℝ) :
    taylorPS (powerFn s τ) = complexify (powerMap s τ) := by
  have hi := hs.log_analytic _ zero_mem_slit
  refine taylor_exp (f := fun z => (τ:ℂ) * logFn s z)
    (analyticAt_const.fun_mul hi) (a := C τ * logMap s) ?_ (by simp)
  rw [taylor_mul analyticAt_const hi, taylor_const, hs.log_taylor,
    map_mul, complexify_C]

theorem UnitParams.power_integral (hs : UnitParams s) {ν : ProbabilityMeasure U}
    (hr : Represents (powerMap s τ) ν) (hz : z ∈ slit) :
    powerFn s τ z = ∫ u : U, resolv z u ∂ν :=
  (taylor_unique (hs.power_analytic τ) (analytic_generating ν)
    ((hs.power_taylor τ).trans hr.taylor.symm) hz).trans (generating_eq ν z)

/-- The probability representation holds throughout the slit plane. -/
theorem UnitParams.representation (hs : UnitParams s) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    ∃ ν : ProbabilityMeasure U, Represents (powerMap s τ) ν ∧
      ∀ z ∈ slit, powerFn s τ z = ∫ u : U, resolv z u ∂ν := by
  obtain ⟨ν, hr⟩ := (hs.hausdorff hτ).measure (powerMap_const s τ)
  exact ⟨ν, hr, fun _ => hs.power_integral hr⟩

end MirrorPeriods.Moments
