module

public import MirrorPeriods.MomentsExtra.Variation

/-!
# A quantitative margin in the upper half-plane from two perturbed observables
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


variable {s : List ℝ} {σ τ : ℝ} {z : ℂ}

theorem UnitParams.varLog_im (hs : UnitParams s) (σ τ : ℝ) (hz : z ∈ slit) :
    (varLog s σ τ z).im =
      τ * ((logFn s z).im - σ * (xMoment s z / periodFn s z).im) := by
  have hr : (varCost s σ τ 0).im = 0 := by
    simp only [varCost, stieltjes_zero, Complex.ofReal_im]
  rw [varLog, shiftCenter, Complex.sub_im, hr, hs.varCost_eq σ τ hz,
    mul_div_assoc, add_div, mul_div_assoc, Complex.im_ofReal_mul, Complex.add_im,
    Complex.im_ofReal_mul, logFn, Complex.sub_im, Complex.ofReal_im]
  ring

theorem UnitParams.variation_phase (hs : UnitParams s) (hσ : σ ∈ Set.Icc (-1:ℝ) 1)
    (hz : 0 < z.im) :
    let y := (logFn s z).im - σ * (xMoment s z / periodFn s z).im
    0 ≤ y ∧ y ≤ π := by
  refine phase_bounds fun τ hτ => ?_
  have h := hs.varLog_positive hσ (τ := τ) ⟨hτ.1.le, hτ.2⟩ hz
  rw [Complex.exp_im, hs.varLog_im σ τ (Or.inr hz.ne')] at h
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)

theorem UnitParams.period_shift (hs : UnitParams s) (hz : z ∈ slit) :
    periodFn s z = 1 + z * xMoment s z := by
  have he : (∫ x, termProfile (fullProfile s) 0 x) = 1 :=
    (hs.law.moment 0).trans (prodAt_zero s)
  rw [periodFn, axis_logistic.shift (hs.law.int 0) hz, he, Complex.ofReal_one, xMoment]

def cutPeriod (s : List ℝ) (t : ℂ) := periodFn s t⁻¹ / t
def cutCost (s : List ℝ) (t : ℂ) := costFn s t⁻¹ / t
def cutLog (s : List ℝ) (t : ℂ) := logFn s t⁻¹

variable {t : ℂ}

theorem inv_im_pos (ht : t.im < 0) : 0 < t⁻¹.im := by
  rw [Complex.inv_im]
  exact div_pos (neg_pos.mpr ht) (Complex.normSq_pos.mpr (by
    exact fun he => ht.ne (by rw [he, Complex.zero_im])))

theorem cutLog_eq (s : List ℝ) (ht : t ≠ 0) :
    cutLog s t = (listMean s:ℂ) - cutCost s t / cutPeriod s t := by
  rw [cutLog, logFn, cutCost, cutPeriod, div_div_div_cancel_right₀ ht]

theorem UnitParams.xMoment_ratio (hs : UnitParams s) (ht : t.im < 0) :
    xMoment s t⁻¹ / periodFn s t⁻¹ = t - (cutPeriod s t)⁻¹ := by
  have hz : t⁻¹ ∈ slit := Or.inr (inv_im_pos ht).ne'
  have hn : t ≠ 0 := fun he => ht.ne (by rw [he, Complex.zero_im])
  have he := hs.period_shift hz
  have hp := hs.period_ne hz
  rw [cutPeriod, inv_div, div_eq_iff hp, sub_mul, div_mul_cancel₀ _ hp, he,
    mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, add_sub_cancel_left]

/-- Both margins have the same explicit lower bound, which is strictly positive
on the interior of the cut after passage to the limit. -/
theorem UnitParams.cut_margin (hs : UnitParams s) (ht : t.im < 0) :
    (t - (cutPeriod s t)⁻¹).im ≤ (cutLog s t).im ∧
    (cutLog s t).im ≤ π - (t - (cutPeriod s t)⁻¹).im := by
  have h1 := hs.variation_phase (σ := 1) ⟨by norm_num, le_rfl⟩ (inv_im_pos ht)
  have h2 := hs.variation_phase (σ := -1) ⟨le_rfl, by norm_num⟩ (inv_im_pos ht)
  simp only [hs.xMoment_ratio ht, one_mul, neg_mul, sub_neg_eq_add] at h1 h2
  exact ⟨sub_nonneg.mp h1.1, le_sub_iff_add_le.mpr h2.2⟩

end MirrorPeriods.Moments
