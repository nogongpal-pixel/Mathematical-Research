import LadderBox.FoldQuadrant
import LadderBox.ActiveDomination

/-! # Projection of the unit cube onto two distinct coordinates -/
namespace LadderBox.Double
noncomputable section
open MeasureTheory Real Set

theorem cubePair_preserving {ι : Type*} [Fintype ι] {j k : ι} (h : j ≠ k) :
    MeasurePreserving (fun y : ι → ℝ => (y j, y k)) (unitCube ι) squareMeasure := by
  classical
  letI : IsProbabilityMeasure unitIntervalMeasure := ⟨by simp [unitIntervalMeasure, Real.volume_Ioo]⟩
  letI : Fintype {i : ι // i = j} := Subtype.fintype (· = j)
  have h1 := measurePreserving_eval (α := fun _ : {i : ι // i = j} => ℝ) (fun _ : {i : ι // i = j} => unitIntervalMeasure) ⟨j,rfl⟩
  have h2 := measurePreserving_eval (α := fun _ : {i : ι // i ≠ j} => ℝ) (fun _ => unitIntervalMeasure) ⟨k,h.symm⟩
  have h3 := measurePreserving_piEquivPiSubtypeProd (α := fun _ : ι => ℝ) (fun _ : ι => unitIntervalMeasure) (· = j)
  have h4 := h1.prod h2
  have h5 := h4.comp (α := ι → ℝ) h3
  exact h5

theorem cubePair_integral {ι : Type*} [Fintype ι] {j k : ι} (h : j ≠ k)
    {g : ℝ × ℝ → ℝ} (hg : Integrable g squareMeasure) :
    (∫ y, g (y j, y k) ∂unitCube ι) = ∫ z, g z ∂squareMeasure := by
  have hm := cubePair_preserving h
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
  rw [hm.map_eq]
  exact hg.aestronglyMeasurable

end
end LadderBox.Double
