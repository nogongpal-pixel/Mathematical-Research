/-
Model ID: GPT-6 (exact ID unavailable)
Character reduction and the explicit necessary torus test.
-/
import Perfect
import Torus
noncomputable section
open scoped MatrixGroups
namespace BKN.Five

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) F
abbrev G := Fˣ × SL × SL
abbrev Character := G →* ℂˣ

def uniformizer : Fˣ := Units.mk0 (5:F) (by norm_num)

def central (χ : Character) : Fˣ →* ℂˣ where
  toFun z := χ (z,1,1)
  map_one' := χ.map_one
  map_mul' x y := by simpa using χ.map_mul (x,1,1) (y,1,1)

def valueAtFive (χ : Character) : ℂ := (central χ uniformizer : ℂˣ)

lemma factors (χ : Character) (z : Fˣ) (A B : SL) :
    χ (z,A,B) = central χ z :=
  let ⟨_,h⟩ := characterFactors χ
  (h z A B).trans (h z 1 1).symm

/-- Cancelling the character on the central unit in the torus test. -/
theorem cancellation (χ : Character) (d : ℕ) (z : Fˣ) (A B : SL) :
    ((χ (uniformizer^d*z,A,B) * (central χ z)⁻¹ : ℂˣ) : ℂ) = valueAtFive χ ^ d := by
  rw [factors, map_mul, map_pow, mul_inv_cancel_right]
  rfl

def Unramified (χ : Character) : Prop :=
  ∀ z : Fˣ, ‖(z:F)‖ = 1 → central χ z = 1

open Classical in
def torusInverse (χ : Character) : ℂ → ℂ → ℂ → ℂ :=
  if Unramified χ then inverseL else fun _ _ _ => 1

/-- Failure of the explicitly expanded torus test for every group character. -/
theorem noCharacter (χ : Character) :
    ¬ TorusTest (valueAtFive χ) (torusInverse χ) :=
  let h := noTorusTest (valueAtFive χ) (central χ uniformizer).ne_zero
  open Classical in
  if hc : Unramified χ then by
    rw [torusInverse, if_pos hc]
    exact fun ht => h (.inl ht)
  else by
    rw [torusInverse, if_neg hc]
    exact fun ht => h (.inr ht)

end BKN.Five
#print axioms BKN.Five.cancellation
#print axioms BKN.Five.noCharacter
