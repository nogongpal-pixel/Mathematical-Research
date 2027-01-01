/- Model ID: GPT-6 (exact ID unavailable) -/
import Haar
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

open Matrix
open scoped MatrixGroups

namespace BKN.Five
variable {F A : Type*} [Field F] [CharZero F] [CommGroup A]

private def slUpper (t : F) : SL(2, F) :=
  ⟨!![1, t; 0, 1], by simp [det_fin_two_of]⟩

private def slLower (t : F) : SL(2, F) :=
  ⟨!![1, 0; t, 1], by simp [det_fin_two_of]⟩

private def slScale (F : Type*) [Field F] [CharZero F] : SL(2, F) :=
  ⟨!![2, 0; 0, 1/2], by norm_num [det_fin_two_of]⟩

private theorem slUpperComm (t : F) :
    slScale F * slUpper (t/3) = slUpper t * slUpper (t/3) * slScale F := by
  simp [SpecialLinearGroup.ext_iff, Fin.forall_fin_two,
    slUpper, slScale]
  ring

private theorem slLowerComm (t : F) :
    slLower (t/3) * slScale F = slScale F * (slLower (t/3) * slLower t) := by
  simp [SpecialLinearGroup.ext_iff, Fin.forall_fin_two, slLower, slScale]
  ring

private theorem mapUpper (χ : SL(2, F) →* A) (t : F) : χ (slUpper t) = 1 :=
  have h := congrArg χ (slUpperComm t)
  mul_right_cancel (b := χ (slUpper (t/3)) * χ (slScale F))
    (by simpa only [map_mul, one_mul, mul_assoc, mul_left_comm, mul_comm] using h.symm)

private theorem mapLower (χ : SL(2, F) →* A) (t : F) : χ (slLower t) = 1 :=
  have h := congrArg χ (slLowerComm t)
  mul_left_cancel (a := χ (slScale F) * χ (slLower (t/3)))
    (by simpa only [map_mul, one_mul, mul_assoc, mul_left_comm, mul_comm] using h.symm)

omit [CharZero F] in
private theorem slFactor (g : SL(2, F)) (hc : g 1 0 ≠ 0) :
    slUpper ((g 0 0 - 1) / g 1 0) * slLower (g 1 0) *
      slUpper ((g 1 1 - 1) / g 1 0) = g :=
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [det_fin_two] using g.det_coe
  by
    simp [SpecialLinearGroup.ext_iff, Fin.forall_fin_two, slLower, slUpper,
      div_mul_cancel₀ _ hc, mul_div_cancel₀ _ hc]
    field_simp
    linear_combination hd

private theorem mapPivot (χ : SL(2, F) →* A) (g : SL(2, F)) (hc : g 1 0 ≠ 0) :
    χ g = 1 :=
  (congrArg χ (slFactor g hc)).symm.trans (by simp [mapUpper, mapLower])

/-- Every multiplicative character of SL₂ over a field of characteristic zero is trivial. -/
theorem sl2CharacterTrivial (χ : SL(2, F) →* A) (g : SL(2, F)) : χ g = 1 :=
  open Classical in
  if hc : g 1 0 = 0 then
    have ha : g 0 0 ≠ 0 := fun h0 =>
      one_ne_zero (α := F) (by simpa only [det_fin_two, hc, h0, zero_mul, mul_zero, sub_zero] using g.det_coe.symm)
    have hp : (slLower (1:F) * g : SL(2, F)) 1 0 ≠ 0 := by simpa [slLower, Matrix.mul_apply, Fin.sum_univ_two, hc] using ha
    by simpa [mapLower] using mapPivot χ _ hp
  else mapPivot χ g hc

/-- The full product character factors through the first coordinate. -/
theorem characterFactors (χ : (Fˣ × SL(2, F) × SL(2, F)) →* A) :
    ∃ θ : Fˣ →* A, ∀ (z : Fˣ) (g h : SL(2, F)), χ (z, g, h) = θ z :=
  let ψ := χ.comp (MonoidHom.inr _ _)
  have hg : ∀ g : SL(2, F), χ (1, g, 1) = 1 :=
    sl2CharacterTrivial (ψ.comp (MonoidHom.inl _ _))
  have hh : ∀ h : SL(2, F), χ (1, 1, h) = 1 :=
    sl2CharacterTrivial (ψ.comp (MonoidHom.inr _ _))
  ⟨χ.comp (MonoidHom.inl _ _), fun z g h =>
    have he : (z,g,h) = (z,1,1) * (1,g,1) * (1,1,h) := by simp
    (congrArg χ he).trans (by rw [map_mul, map_mul, hg, hh, mul_one, mul_one]; rfl)⟩

end BKN.Five

