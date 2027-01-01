/- Model ID: GPT-6 (exact ID unavailable)
The compact-picture torus coefficient as a group integral. -/
import CircleTest
import FiniteModel
import Invariant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
namespace BKN.Five
open MeasureTheory Filter Topology

def logFive : ℝ → ℤ := Function.invFun fun m : ℤ => (5:ℝ)^m

lemma logFive_pow (m : ℤ) : logFive ((5:ℝ)^m) = m :=
  Function.leftInverse_invFun (zpow_right_injective₀ (by norm_num : (0:ℝ)<5) (by norm_num)) m

def degree (g : G) : ℤ := -logFive ‖(g.1:F)‖
def exponent (A : SL) : ℤ := logFive (bottom A)

lemma degree_sample (d : ℕ) (i j : ℤ) (p : F × F) : degree (sample d i j p) = (d:ℤ) := by
  change -logFive ‖((uniformizer^d : Fˣ):F)‖ = _
  rw [centralNorm, ← zpow_natCast, ← zpow_neg, logFive_pow, neg_neg]

lemma degree_right (g k : G) (h : K k) : degree (g*k) = degree g := by
  change -logFive ‖(g.1:F)*(k.1:F)‖ = _
  rw [norm_mul, h.1, mul_one]
  rfl

lemma exponent_triangular (m : ℤ) (x : F) : exponent (triangular m x) = m := by
  change logFive (max ‖(0:F)‖ ‖(5:F)^(-m)‖) = _
  rw [norm_zero, max_eq_right (norm_nonneg _), diagonalInt, neg_neg, logFive_pow]

def spherical (X Y Z : ℂ) (g : G) : ℂ :=
  let m := exponent g.2.1
  let n := exponent g.2.2
  (5:ℂ)^(-(m+n)) * X^degree g * Y^m * Z^n

def unitPart (χ : Character) (g : G) : ℂˣ :=
  χ g / (central χ uniformizer)^degree g

def pairAt (χ : Character) (X Y Z : ℂ) (g k : G) : ℂ :=
  ((unitPart χ (k*g))⁻¹ * χ k : ℂˣ) * spherical X Y Z (k*g)

def testFn (g : G) : ℂ := integralBox.indicator (fun _ => 1) (project g)
def raw (χ : Character) (X Y Z : ℂ) (g : G) : ℂ :=
  valueAtFive χ ^ degree g * testFn g * spherical X Y Z g

lemma testFn_eq (g h : G) (he : project g ∈ integralBox ↔ project h ∈ integralBox) :
    testFn g = testFn h := by
  unfold testFn
  by_cases hh : project h ∈ integralBox
  · rw [Set.indicator_of_mem (he.mpr hh),Set.indicator_of_mem hh]
  · rw [Set.indicator_of_notMem (mt he.mp hh),Set.indicator_of_notMem hh]

lemma raw_right (χ : Character) (X Y Z : ℂ) (g k : G) (h : K k) :
    raw χ X Y Z (g*k) = raw χ X Y Z g := by
  have h₁ : exponent (g*k).2.1 = exponent g.2.1 :=
    congrArg logFive (bottom_right _ _ h.2.1)
  have h₂ : exponent (g*k).2.2 = exponent g.2.2 :=
    congrArg logFive (bottom_right _ _ h.2.2)
  simp only [raw, spherical, degree_right g k h, h₁, h₂, testFn_eq _ _ (box_right g k h)]

lemma raw_zero (χ : Character) (X Y Z : ℂ) (g : G) (h : 1 < ‖(g.1:F)‖) :
    raw χ X Y Z g = 0 :=
  let hn : project g ∉ integralBox :=
    fun hg => (not_le.mpr h) ((integralBox_iff g.1 g.2.1 g.2.2).mp hg).1
  by simp only [raw, testFn, Set.indicator_of_notMem hn, mul_zero, zero_mul]

lemma paired (χ : Character) (X Y Z : ℂ) (g k : G) (h : K k) :
    (χ g : ℂ) * testFn g * pairAt χ X Y Z g k = raw χ X Y Z (k*g) :=
  let eq : χ g * ((unitPart χ (k*g))⁻¹ * χ k) = (central χ uniformizer)^degree (k*g) := by
    rw [unitPart, map_mul]
    rw [← mul_assoc, mul_right_comm, mul_comm (χ g), inv_div, mul_div_cancel]
  let eq' : (χ g : ℂ) * ((unitPart χ (k*g))⁻¹ * χ k : ℂˣ) =
      valueAtFive χ ^ degree (k*g) :=
    (congrArg (fun u : ℂˣ => (u:ℂ)) eq).trans (Units.val_zpow_eq_zpow_val _ _)
  by
    unfold pairAt raw
    rw [testFn_eq _ _ (box_left g k h), ← eq']
    ac_rfl

variable [MeasurableSpace G]

def zeta (dg dk : Measure G) (f : G → ℂ) (χ : Character) (X Y Z : ℂ) : ℂ :=
  ∫ g, (χ g : ℂ) * f g * (∫ k, pairAt χ X Y Z g k ∂dk) ∂dg

def absolute (dg dk : Measure G) (f : G → ℂ) (χ : Character) (X Y Z : ℂ) : Prop :=
  Integrable (Function.uncurry fun g k => (χ g : ℂ) * f g * pairAt χ X Y Z g k) (dg.prod dk)

lemma unfoldZeta [MeasurableMul G] (dg dk : Measure G) [dg.IsMulLeftInvariant]
    [SFinite dg] [IsProbabilityMeasure dk] (hk : ∀ᵐ k ∂dk, K k)
    (χ : Character) (X Y Z : ℂ) (h : absolute dg dk testFn χ X Y Z) :
    Integrable (raw χ X Y Z) dg ∧ zeta dg dk testFn χ X Y Z = ∫ g, raw χ X Y Z g ∂dg := by
  unfold absolute at h
  constructor
  · obtain ⟨k,hk',hi⟩ := (hk.and h.prod_left_ae).exists
    have hh : Integrable (fun g => raw χ X Y Z (k*g)) dg :=
      hi.congr (Eventually.of_forall fun g => paired χ X Y Z g k hk')
    have h' := (measurePreserving_mul_left dg k⁻¹).integrable_comp_of_integrable hh
    simpa only [Function.comp_def, mul_inv_cancel_left] using h'
  · unfold zeta
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap h]
    have he : ∀ᵐ k ∂dk, (∫ g, (χ g : ℂ) * testFn g * pairAt χ X Y Z g k ∂dg)
        = ∫ g, raw χ X Y Z g ∂dg :=
      hk.mono fun k h' =>
        (integral_congr_ae (Eventually.of_forall fun g => paired χ X Y Z g k h')).trans
          (integral_mul_left_eq_self _ k)
    rw [integral_congr_ae he, integral_const]
    simp

end BKN.Five
