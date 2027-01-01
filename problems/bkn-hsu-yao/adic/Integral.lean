/-
Model ID: GPT-6 (exact ID unavailable)
The compact open box and the unipotent integral on its group restriction.
-/
import Size
import MaxEntry
import Box
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace BKN.Five

theorem boxCriterion (d : ℕ) (z : Fˣ) (hz : ‖(z:F)‖ = ((5:ℝ)^d)⁻¹) (A B : SL) :
    project (z,A,B) ∈ integralBox ↔
      ∃ i j : ℕ, 2*i+j ≤ 2*d ∧ atMost A i ∧ atMost B j :=
  let hz₂ := squareNorm d _ hz
  (integralBox_iff z A B).trans
    ⟨fun ⟨_,_,_,_,h⟩ =>
      let ⟨i,hA,r,s,ha⟩ := maxEntry A
      let ⟨j,hB,t,u,hb⟩ := maxEntry B
      let h₀ : ‖(z:F)^2 * (A r s * A r s * B t u)‖ ≤ 1 :=
        by simpa only [mul_assoc] using h (r,s) (r,s) (t,u)
      let h₁ := (scaleBound (2*d) _ _ hz₂).mp h₀
      let h₂ : (5:ℝ)^(2*i+j) ≤ 5^(2*d) :=
        by simpa only [norm_mul, ha, hb, pow_add, two_mul] using h₁
      ⟨i,j,(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 5)).mp h₂,hA,hB⟩,
     fun ⟨i,j,hij,hA,hB⟩ =>
      ⟨hz.le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))),
       fun r => (scaleBound d _ _ hz).mpr (increase (hA r.1 r.2) (by omega)),
       fun t => (scaleBound (2*d) _ _ hz₂).mpr (increase (hB t.1 t.2) (by omega)),
       fun r t => by
         rw [mul_assoc]
         exact (scaleBound (2*d) _ _ hz₂).mpr
           (increase (productBound _ _ _ _ (hA r.1 r.2) (hB t.1 t.2)) (by omega)),
       fun r s t => by
         rw [mul_assoc ((z:F)^2 * _) _ _, mul_assoc]
         exact (scaleBound (2*d) _ _ hz₂).mpr
           (increase (productBound _ _ _ _ (hA r.1 r.2)
             (productBound _ _ _ _ (hA s.1 s.2) (hB t.1 t.2))) (by omega))⟩⟩

def sample (d : ℕ) (m n : ℤ) (p : F × F) : G :=
  (uniformizer^d, triangular m p.1, triangular n p.2)

theorem sampleCriterion (d : ℕ) (m n : ℤ) (p : F × F) :
    project (sample d m n p) ∈ integralBox ↔ p ∈ domain d m n :=
  (boxCriterion d _ (centralNorm d) (triangular m p.1) (triangular n p.2)).trans
    (by simp only [triangularBound, domain, Set.mem_setOf_eq])

open MeasureTheory
local instance : MeasurableSpace F := borel F

def integral (U : Set Space) (χ : Character) (d : ℕ) (m n : ℤ) : ℂ :=
  ∫ p, (χ (sample d m n p) : ℂ) *
    ((U.indicator (fun _ => (1:ℝ)) (project (sample d m n p)) : ℝ) : ℂ) ∂μ

theorem integral_eq (χ : Character) (d : ℕ) (m n : ℤ) :
    integral integralBox χ d m n = valueAtFive χ ^ d * (mass d m n : ℂ) :=
  let eq (p : F × F) : (χ (sample d m n p) : ℂ) = valueAtFive χ ^ d := by
    simp only [sample, factors, map_pow]
    rfl
  let ind (p : F × F) : integralBox.indicator (fun _ => (1:ℝ)) (project (sample d m n p)) =
      (domain d m n).indicator 1 p := by
    by_cases hp : p ∈ domain d m n
    · rw [Set.indicator_of_mem ((sampleCriterion d m n p).mpr hp), Set.indicator_of_mem hp]
      rfl
    · rw [Set.indicator_of_notMem (mt (sampleCriterion d m n p).mp hp), Set.indicator_of_notMem hp]
  calc
    _ = ∫ p, valueAtFive χ ^ d * (((domain d m n).indicator 1 p : ℝ) : ℂ) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => by rw [eq, ind])
    _ = _ := by rw [integral_const_mul, integral_complex_ofReal]; rfl
end BKN.Five
