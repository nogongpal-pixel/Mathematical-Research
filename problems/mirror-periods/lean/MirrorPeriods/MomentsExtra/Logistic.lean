module

public import MirrorPeriods.MomentsExtra.Prekopa
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Logistic coordinates turn multiplication into a volume-preserving shear
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory Set


@[simp] theorem exp_softplus (x : ℝ) : Real.exp (softplus x) = 1 + Real.exp x :=
  Real.exp_log (by positivity)

theorem logistic_exp (x : ℝ) : logistic x = Real.exp (-softplus x) := by
  simp [logistic, Real.exp_neg]

theorem softplus_reflect (x : ℝ) : softplus x = x + softplus (-x) := by
  apply Real.exp_injective
  simp [Real.exp_add, Real.exp_neg, mul_add, (Real.exp_pos x).ne', add_comm]

theorem softplus_mono : Monotone softplus :=
  fun _ _ h => Real.log_le_log (by positivity) (add_le_add_right (Real.exp_le_exp.mpr h) _)

theorem logistic_anti : Antitone logistic :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (Real.exp_le_exp.mpr h) _)

theorem softplus_deriv (x : ℝ) : HasDerivAt softplus (1 - logistic x) x := by
  have h := ((Real.hasDerivAt_exp x).const_add 1).log (show 1 + Real.exp x ≠ 0 by positivity)
  rw [show 1 - logistic x = Real.exp x / (1 + Real.exp x) by
    rw [logistic, sub_eq_iff_eq_add, ← add_div, add_comm (Real.exp x),
      div_self (by positivity)]]
  exact h

theorem logistic_deriv (x : ℝ) :
    HasDerivAt logistic (logistic x * (logistic x - 1)) x := by
  have h := (softplus_deriv x).neg.exp
  simpa only [Pi.neg_apply, ← logistic_exp, neg_sub] using! h

theorem softplus_mid (x y : ℝ) :
    softplus ((x+y)/2) ≤ (softplus x + softplus y)/2 := by
  rw [le_div_iff₀ (by norm_num : 0 < (2:ℝ)), mul_two, ← Real.exp_le_exp,
    Real.exp_add, Real.exp_add]
  simp only [exp_softplus]
  have hx : Real.exp x = (Real.exp (x/2))^2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hy : Real.exp y = (Real.exp (y/2))^2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [add_div, Real.exp_add, hx, hy]
  nlinarith only [sq_nonneg (Real.exp (x/2)-Real.exp (y/2))]

def logX (w z : ℝ) := w - softplus (-z)
def logY (w z : ℝ) := w - softplus (z + softplus w)

theorem logY_eq (w z : ℝ) :
    logY w z = logX w z - softplus (logX w z) - z := by
  apply Real.exp_injective
  simp only [logY, logX, Real.exp_sub, exp_softplus, Real.exp_add, Real.exp_neg]
  field_simp
  ring

theorem softplus_add (w z : ℝ) :
    softplus w = softplus (logX w z) + softplus (logY w z) := by
  apply Real.exp_injective
  rw [Real.exp_add, exp_softplus, exp_softplus, exp_softplus, logY_eq]
  simp only [logX, Real.exp_sub, exp_softplus, Real.exp_neg]
  field_simp
  ring

theorem logistic_mul (w z : ℝ) :
    logistic w = logistic (logX w z) * logistic (logY w z) := by
  rw [logistic_exp, softplus_add w z, neg_add, Real.exp_add, ← logistic_exp, ← logistic_exp]

theorem logX_mono (z : ℝ) : Monotone (fun w => logX w z) :=
  fun _ _ h => sub_le_sub_right h _

theorem logY_mono (z : ℝ) : Monotone (fun w => logY w z) := by
  intro x y h
  have hneg (w : ℝ) : logY w z = -softplus (-logX w z) - z := by
    rw [logY_eq, softplus_reflect (logX w z), sub_add_cancel_left]
  simp only [hneg]
  exact sub_le_sub_right (neg_le_neg (softplus_mono (neg_le_neg (logX_mono z h)))) _

theorem logX_bound (w z : ℝ) : logX w z ≤ w + z := by
  rw [logX, softplus_reflect (-z)]
  linarith only [softplus_pos (- -z)]

theorem logY_bound (w z : ℝ) : logY w z ≤ w - z := by
  rw [logY, softplus_reflect (z + softplus w)]
  linarith only [softplus_pos w, softplus_pos (-(z + softplus w))]

theorem logX_mid (w u z t : ℝ) :
    (logX w z + logX u t)/2 ≤ logX ((w+u)/2) ((z+t)/2) := by
  unfold logX
  rw [← neg_div, neg_add]
  linarith only [softplus_mid (-z) (-t)]

theorem logY_mid (w u z t : ℝ) :
    (logY w z + logY u t)/2 ≤ logY ((w+u)/2) ((z+t)/2) := by
  unfold logY
  have h : (z+t)/2 + softplus ((w+u)/2) ≤ (z + softplus w + (t + softplus u))/2 :=
    by linarith only [softplus_mid w u]
  linarith only [(softplus_mono h).trans (softplus_mid (z + softplus w) (t + softplus u))]

def foldLog (p : ℝ × ℝ) := (logX p.1 p.2, logY p.1 p.2)

theorem preserving_foldLog : MeasurePreserving foldLog
    ((volume : Measure ℝ).prod volume) (volume.prod volume) := by
  have hx := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
    (g := fun z w => logX w z) (measurable_snd.sub
      (softplus_continuous.measurable.comp measurable_fst.neg))
    (ae_of_all _ fun z => (measurePreserving_sub_right volume (softplus (-z))).map_eq)
  have hy := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
    (g := fun x z => x - softplus x + -z)
    ((measurable_fst.sub (softplus_continuous.measurable.comp measurable_fst)).add
      measurable_snd.neg)
    (ae_of_all _ fun x => ((measurePreserving_add_left volume (x - softplus x)).comp
      (Measure.measurePreserving_neg _)).map_eq)
  have h := hy.comp (Measure.measurePreserving_swap.comp (hx.comp Measure.measurePreserving_swap))
  unfold foldLog
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, id_eq, logY_eq,
    sub_eq_add_neg] using! h

theorem integral_fold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Integrable F ((volume : Measure ℝ).prod volume)) :
    Integrable (fun w : ℝ => ∫ z : ℝ, F (logX w z, logY w z)) ∧
    (∫ w : ℝ, ∫ z : ℝ, F (logX w z, logY w z)) = ∫ p, F p ∂volume.prod volume := by
  have h := preserving_foldLog
  have hi := (h.integrable_comp hF.aestronglyMeasurable).mpr hF
  refine ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans ?_⟩
  have hm := integral_map h.measurable.aemeasurable
    (f := F) (μ := (volume : Measure ℝ).prod volume) (h.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [h.map_eq] at hm
  exact hm.symm

end MirrorPeriods.Moments
