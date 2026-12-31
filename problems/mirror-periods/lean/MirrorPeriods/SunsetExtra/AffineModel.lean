module

public import MirrorPeriods.SunsetExtra.GapMoments
public import MirrorPeriods.SunsetExtra.Radius
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The linear model of the inverse at the first singularity
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {z : ℂ}

theorem mean_pos (hn : 4 ≤ n) : 0 < reciprocalMean n :=
  zero_lt_one.trans_le (reciprocal_ge hn)

/-- The first-order preimage of `v` in dimensionless variables. -/
def affinePreimage (n : ℕ) (v : ℂ) :=
  1 + (v - 1) / (reciprocalMean n : ℂ)

/-- Random variable in the logarithmic model. -/
def affineWalk (x : Angles n) :=
  scaled x / (1 + (reciprocalMean n - 1) * (1 - scaled x))

def torusLog (U : Angles n → ℝ) (v : ℂ) :=
  ∫ x, -Complex.log (1 - v * (U x : ℂ)) ∂torus n

/-- The logarithm containing the dominant Taylor coefficients. -/
def modelLog (n : ℕ) := torusLog (affineWalk (n := n))

theorem affineDenom_ge (hn : 4 ≤ n) (x : Angles n) :
    1 ≤ 1 + (reciprocalMean n - 1) * (1 - scaled x) :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (reciprocal_ge hn))
    (sub_nonneg.mpr (scaled_le x)))

theorem affineWalk_nn (hn : 4 ≤ n) (x : Angles n) :
    0 ≤ affineWalk x := div_nonneg (scaled_nn _) (zero_le_one.trans (affineDenom_ge hn x))

theorem affineWalk_le (hn : 4 ≤ n) (x : Angles n) :
    affineWalk x ≤ scaled x := div_le_self (scaled_nn x) (affineDenom_ge hn x)

theorem affineWalk_continuous (hn : 4 ≤ n) : Continuous (affineWalk (n := n)) :=
  Continuous.div continuous_scaled (by fun_prop)
    (fun x => (zero_lt_one.trans_le (affineDenom_ge hn x)).ne')

theorem affineWalk_edge (hn : 4 ≤ n) :
    EdgeComparison (affineWalk (n := n)) scaled (reciprocalMean n) := by
  let H : ℝ → ℝ := fun t => t / (1 + (reciprocalMean n - 1)*(1-t))
  have hH : H 1 = 1 := by simp [H]
  have hd : HasDerivAt H (reciprocalMean n) 1 := by
    have h := (((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul (reciprocalMean n-1)).const_add 1
    convert (hasDerivAt_id' (1:ℝ)).fun_div h (by simp) using 1
    simp
  refine ⟨mean_pos hn,affineWalk_continuous hn,continuous_scaled,affineWalk_nn hn,
    scaled_nn,scaled_le,⟨1,zero_lt_one,?_⟩,⟨H,hH,hd,?_⟩,⟨H,hH,hd,?_⟩⟩
  · exact fun x => by rw [one_mul]; exact sub_le_sub_left (affineWalk_le hn x) _
  · exact Eventually.of_forall fun _ x hx => hx ▸ le_rfl
  exact Eventually.of_forall fun _ x hx => hx ▸ le_rfl

theorem affineWalk_limit (hn : 4 ≤ n) :
    PowerLimit (torusPower (affineWalk (n := n))) (alpha n)
      (walkConstant n / (reciprocalMean n)^alpha n) :=
  (affineWalk_edge hn).transfer (moment_powerLimit hn)

variable {U : Angles n → ℝ}

theorem torusLog_hasSum (hU : Continuous U) (h₀ : ∀ x, 0 ≤ U x) (h₁ : ∀ x, U x ≤ 1)
    (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => z^m * ((torusPower U m : ℂ) / m)) (torusLog U z) := by
  let F := fun (m : ℕ) x => (z * (U x : ℂ))^m / (m:ℂ)
  have hu : ∀ x, ‖z * (U x : ℂ)‖ ≤ ‖z‖ := by
    intro x
    rw [norm_mul,Complex.norm_of_nonneg (h₀ x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (h₁ x)
  have h : HasSum (fun m => ∫ x, F m x ∂torus n) (torusLog U z) := by
    refine hasSum_integral_of_dominated_convergence (F := F) (fun m _ => ‖z‖^m)
      (fun _ => (int_torus (by unfold F; fun_prop)).aestronglyMeasurable) ?_
      (Eventually.of_forall fun _ => summable_geometric_of_lt_one (norm_nonneg _) hz)
      (integrable_const _) ?_
    · intro m
      refine Eventually.of_forall fun x => ?_
      simp only [F,norm_div,norm_pow,Complex.norm_natCast]
      by_cases hm : m = 0
      · simp [hm]
      apply (div_le_self (by positivity) (show (1:ℝ) ≤ m from
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)).trans
      exact pow_le_pow_left₀ (norm_nonneg _) (hu x) _
    exact Eventually.of_forall fun x => Complex.hasSum_taylorSeries_neg_log
      ((hu x).trans_lt hz)
  refine h.congr_fun fun m => ?_
  rw [torusPower,← integral_complex_ofReal,← integral_div,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_pow,F,mul_pow,mul_div_assoc]

def taylorCoeff (f : ℂ → ℂ) (m : ℕ) := (taylorSeries f).coeff m

theorem taylorCoeff_formula (f : ℂ → ℂ) (m : ℕ) :
    taylorCoeff f m = iteratedDeriv m f 0 / (m.factorial:ℂ) := by
  exact FormalMultilinearSeries.coeff_ofScalars

def CoeffLimit (f : ℂ → ℂ) (p : ℝ) (C : ℂ) :=
  Tendsto (fun m : ℕ => (((m:ℝ)^p:ℝ):ℂ) * taylorCoeff f m) atTop (𝓝 C)

theorem torusLog_series (hU : Continuous U) (h₀ : ∀ x, 0 ≤ U x) (h₁ : ∀ x, U x ≤ 1) :
    HasFPowerSeriesAt (torusLog U)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (torusPower U m : ℂ) / m) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  simp only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add]
  exact torusLog_hasSum hU h₀ h₁ (by simpa [Metric.mem_ball] using hz)

theorem torusLog_coeff (hU : Continuous U) (h₀ : ∀ x, 0 ≤ U x) (h₁ : ∀ x, U x ≤ 1)
    (m : ℕ) : taylorCoeff (torusLog U) m = (torusPower U m : ℂ) / m := by
  have h := torusLog_series hU h₀ h₁
  have he : HasFPowerSeriesAt (torusLog U) (taylorSeries (torusLog U)) 0 :=
    h.analyticAt.hasFPowerSeriesAt
  rw [taylorCoeff,he.eq_formalMultilinearSeries h,FormalMultilinearSeries.coeff_ofScalars]

theorem modelLog_limit (hn : 4 ≤ n) :
    CoeffLimit (modelLog n) (alpha n + 1)
      ((walkConstant n / (reciprocalMean n)^alpha n:ℝ) : ℂ) := by
  have h := affineWalk_limit hn
  unfold PowerLimit at h
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp := (Nat.cast_pos (α := ℝ)).mpr hm
  rw [Function.comp_apply,modelLog,torusLog_coeff (affineWalk_continuous hn) (affineWalk_nn hn)
    (fun x => (affineWalk_le hn x).trans (scaled_le x)),Real.rpow_add_one hp.ne']
  push_cast
  rw [mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

end MirrorPeriods.Sunset
