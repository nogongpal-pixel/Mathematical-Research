module

public import MirrorPeriods.MomentsExtra.Analytic

/-!
# Positive real kernels and the beta tilt on the negative real axis
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def weightR (x u : ℝ) := (1 - x*u)⁻¹

variable {x u : ℝ}

theorem ofReal_slit (hx : x < 1) : (x:ℂ) ∈ slit := Or.inl hx

theorem weightR_pos (hx : x < 1) (hu : u ∈ U) : 0 < weightR x u := by
  refine inv_pos.mpr (sub_pos.mpr ?_)
  rcases hu.1.eq_or_lt with he | he
  · simp [← he]
  exact (mul_lt_mul_of_pos_right hx he).trans_le (by simpa using hu.2)

theorem resolv_real (x u : ℝ) : resolv x u = (weightR x u : ℂ) := by
  simp [resolv, weightR]

theorem weightR_upper (hx : 0 ≤ x) (hu : 0 ≤ u) : weightR (-x) u ≤ 1 := by
  rw [weightR, neg_mul, sub_neg_eq_add]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hx hu))

theorem weightR_lower (hx : 0 ≤ x) (hu : u ∈ U) :
    (1 + x)⁻¹ ≤ weightR (-x) u := by
  rw [weightR, neg_mul, sub_neg_eq_add]
  simpa only [one_div] using one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx hu.1))
    (add_le_add_right (mul_le_of_le_one_right hx hu.2) _)

def tilted (f : ℝ → ℝ) (x : ℝ) := ∫ t, f t * weightR x (logistic t)

theorem stieltjes_real (f : ℝ → ℝ) (x : ℝ) :
    stieltjes volume logistic f (x:ℂ) = (tilted f x : ℂ) := by
  simp only [stieltjes, tilted, resolv_real, ← Complex.ofReal_mul, integral_complex_ofReal]

theorem integrable_tilt {f : ℝ → ℝ} (hf : Integrable f) (hx : x < 1) :
    Integrable (fun t => f t * weightR x (logistic t)) := by
  have h := (axis_logistic.integrable hf (ofReal_slit hx)).re
  simpa only [RCLike.re_to_complex, resolv_real, Complex.re_ofReal_mul, Complex.ofReal_re]
    using! h

theorem tilted_pos {f : ℝ → ℝ} (hf : Integrable f) (hp : ∀ t, 0 < f t) (hx : x < 1) :
    0 < tilted f x :=
  integral_positive (integrable_tilt hf hx) (ae_of_all _ fun t =>
    mul_pos (hp t) (weightR_pos hx (axis_logistic.mem t)))

def realLog (s : List ℝ) (x : ℝ) :=
  listMean s - tilted (logTerm (fullProfile s) 0) x / tilted (termProfile (fullProfile s) 0) x

theorem logFn_real (s : List ℝ) (x : ℝ) : logFn s x = (realLog s x : ℂ) := by
  simp only [logFn, realLog, periodFn, costFn, stieltjes_real, Complex.ofReal_sub,
    Complex.ofReal_div]

theorem powerFn_real (s : List ℝ) (τ x : ℝ) :
    powerFn s τ x = (Real.exp (τ * realLog s x) : ℂ) := by
  simp only [powerFn, logFn_real, Complex.ofReal_exp, Complex.ofReal_mul]

variable {s : List ℝ} {τ : ℝ}

theorem UnitParams.realLog_le (hs : UnitParams s) (hx : x < 1) : realLog s x ≤ listMean s :=
  sub_le_self _ (div_nonneg
    (tilted_pos (hs.law.int_log 0) (fun t => mul_pos (softplus_pos t) (hs.law.term_pos 0 t)) hx).le
    (tilted_pos (hs.law.int 0) (hs.law.term_pos 0) hx).le)

theorem UnitParams.power_real (hs : UnitParams s) {ν : ProbabilityMeasure U}
    (hr : Represents (powerMap s τ) ν) (hx : x < 1) :
    Real.exp (τ * realLog s x) = ∫ u : U, weightR x u ∂ν := by
  apply Complex.ofReal_injective
  simpa only [powerFn_real, resolv_real, integral_complex_ofReal] using!
    hs.power_integral hr (ofReal_slit hx)

theorem int_weightR (ν : ProbabilityMeasure U) (hx : x < 1) :
    Integrable (fun u : U => weightR x u) (ν : Measure U) := by
  have h := (axis_unit.integrable (μ := (ν:Measure U)) (f := 1)
    (integrable_const _) (ofReal_slit hx)).re
  simpa [RCLike.re_to_complex, resolv_real] using! h

/-! On one beta factor, weighting by `1/(1+uX)` translates the log coordinate
through `log (1+u)`, up to a common positive factor. -/

theorem beta_translate (a x : ℝ) (hu : 0 ≤ u) :
    termProfile (betaProfile a) 0 x * weightR (-u) (logistic x) =
      Real.exp (-a * Real.log (1+u)) *
        termProfile (betaProfile a) 0 (x - Real.log (1+u)) := by
  let d := Real.log (1+u)
  have he : Real.exp d = 1+u := Real.exp_log (by positivity)
  have he' : Real.exp (-a*d) * Real.exp ((1-a)*(x-d)) =
      Real.exp ((1-a)*x) / (1+u) := by
    rw [← he, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  simp only [termProfile, betaProfile, rawBeta, logistic, weightR, pow_zero, mul_one,
    neg_mul u, sub_neg_eq_add, Real.exp_sub, Real.exp_log (by positivity : 0 < 1+u)]
  rw [← mul_assoc (Real.exp _), ← mul_div_assoc (Real.exp (-a*d)), he']
  field_simp
  ring

def reflectMean (a : ℝ) :=
  ∫ x, softplus (-x) * termProfile (betaProfile a) 0 x

def tiltGap (f : ℝ → ℝ) (u b x : ℝ) :=
  (softplus x + b) * termProfile f 0 x * weightR (-u) (logistic x)

variable {f : ℝ → ℝ}

theorem tiltGap_eq (f : ℝ → ℝ) (u b : ℝ) :
    tiltGap f u b = fun x =>
      logTerm f 0 x * weightR (-u) (logistic x) +
        b * (termProfile f 0 x * weightR (-u) (logistic x)) := by
  ext x
  simp only [tiltGap, logTerm, add_mul, mul_assoc]

theorem int_tiltGap (hf : Integrable (termProfile f 0)) (hg : Integrable (logTerm f 0))
    (hu : 0 ≤ u) (b : ℝ) : Integrable (tiltGap f u b) := by
  have hn := lt_of_le_of_lt (neg_nonpos.mpr hu) zero_lt_one
  rw [tiltGap_eq]
  exact (integrable_tilt hg hn).add ((integrable_tilt hf hn).const_mul b)

theorem total_tiltGap (hf : Integrable (termProfile f 0)) (hg : Integrable (logTerm f 0))
    (hu : 0 ≤ u) (b : ℝ) :
    total (tiltGap f u b) = tilted (logTerm f 0) (-u) + b * tilted (termProfile f 0) (-u) := by
  have hn := lt_of_le_of_lt (neg_nonpos.mpr hu) zero_lt_one
  rw [total, tiltGap_eq, integral_add (integrable_tilt hg hn)
    ((integrable_tilt hf hn).const_mul b), integral_const_mul, tilted, tilted]

theorem le_softplus (x : ℝ) : x ≤ softplus x := by
  rw [softplus_reflect x]
  exact le_add_of_nonneg_right (softplus_pos _).le

theorem beta_gap {a b : ℝ} (ha : Inside a) (hu : 0 ≤ u)
    (hb : reflectMean a ≤ b + Real.log (1+u)) :
    0 ≤ total (tiltGap (betaProfile a) u b) := by
  let d := Real.log (1+u)
  let r := Real.exp (-a*d)
  let T := termProfile (betaProfile a) 0
  let h (x : ℝ) := r * (reflectMean a * T x - softplus (-x) * T x)
  have hh : Integrable h := (((beta_integrable ha 0).const_mul (reflectMean a)).sub
    (beta_reflect_integrable ha 0)).const_mul r
  have hz : (∫ x, h x) = 0 := by
    unfold h T
    rw [integral_const_mul,
      integral_sub ((beta_integrable ha 0).const_mul _) (beta_reflect_integrable ha 0),
      integral_const_mul]
    change r * (reflectMean a * total T - reflectMean a) = 0
    rw [show total T = 1 from beta_total ha, mul_one, sub_self, mul_zero]
  rw [← hz, ← integral_sub_right_eq_self h d, total]
  refine integral_mono (hh.comp_sub_right d)
    (int_tiltGap (beta_integrable ha 0) (beta_log_integrable ha 0) hu b) fun x => ?_
  rw [tiltGap, mul_assoc, beta_translate a x hu]
  change r * (reflectMean a * T (x-d) - softplus (-(x-d)) * T (x-d)) ≤
    (softplus x+b) * (r*T (x-d))
  rw [← sub_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le
    ((beta_profile ha).term_pos 0 _).le)
  change reflectMean a ≤ b + d at hb
  linarith only [hb, le_softplus x, le_softplus (-(x-d))]

end MirrorPeriods.Moments
