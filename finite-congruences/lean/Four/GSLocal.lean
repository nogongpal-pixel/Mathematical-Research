import Four.GSDefs
import Mathlib.RingTheory.AdjoinRoot

/-! Lift a polynomial quotient map to the ring of rational functions regular at
the chosen residue point. The proof of divisibility uses the reduced denominator
only to clear an equality in the field. -/
namespace Four.GS
noncomputable section
open Polynomial
open scoped nonZeroDivisors

lemma q_ne : q ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero

lemma q_inf (j : ℕ) (hj : 0 < j) : q^j ≠ 1 := by
  simpa only [map_sub, map_pow, map_one, C_1, sub_ne_zero, q]
    using RatFunc.algebraMap_ne_zero (X_pow_sub_C_ne_zero hj (1:ℚ))

variable {U E : Type} [CommRing U] [Field E]
variable (φ : ℚ[X] →+* U) (e : U →+* E)

abbrev good := E⁰.comap (e.comp φ).toMonoidHom
abbrev Regular := Localization (good φ e)

lemma in_good {p : ℚ[X]} : p ∈ good φ e ↔ e (φ p) ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero

lemma good_ne (b : good φ e) : IsUnit (algebraMap ℚ[X] F b.val) :=
  isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero (fun h =>
    (in_good φ e).mp b.property (by simp [h])))

def inj : Regular φ e →+* F := IsLocalization.lift (good_ne φ e)

lemma inj_poly (p : ℚ[X]) :
    inj φ e (algebraMap ℚ[X] (Regular φ e) p) = algebraMap ℚ[X] F p :=
  IsLocalization.lift_eq (good_ne φ e) p

lemma inj_injective : Function.Injective (inj φ e) := by
  refine (IsLocalization.lift_injective_iff (good_ne φ e)).mpr (fun x y => ⟨?_, ?_⟩)
  · exact fun h => by simpa only [inj_poly] using congrArg (inj φ e) h
  · exact fun h => congrArg _ ((RatFunc.algebraMap_injective ℚ) h)

variable (he : ∀ t : U, e t ≠ 0 → IsUnit t)
def project (he : ∀ t : U, e t ≠ 0 → IsUnit t) : Regular φ e →+* U :=
  IsLocalization.lift (g := φ) (fun b : good φ e => he _ ((in_good φ e).mp b.property))

lemma project_poly (p : ℚ[X]) :
    project φ e he (algebraMap ℚ[X] (Regular φ e) p) = φ p :=
  IsLocalization.lift_eq _ p

lemma unit_of_residue (t : Regular φ e) (ht : e (project φ e he t) ≠ 0) : IsUnit t := by
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj (good φ e) t
  refine isUnit_of_mul_isUnit_left (y := algebraMap ℚ[X] (Regular φ e) b.val) ?_
  refine hab.symm ▸ IsLocalization.map_units (M := good φ e) (Regular φ e) ⟨a, (in_good φ e).mpr ?_⟩
  simpa only [← project_poly φ e he a, ← show t * algebraMap ℚ[X] (Regular φ e) b.val =
      algebraMap ℚ[X] (Regular φ e) a from hab, map_mul, project_poly φ e he b.val]
    using mul_ne_zero ht ((in_good φ e).mp b.property)

lemma numerator (t : Regular φ e) (ht : project φ e he t = 0) :
    φ (inj φ e t).num = 0 := by
  suffices h : algebraMap ℚ[X] (Regular φ e) (inj φ e t).num =
      t * algebraMap ℚ[X] (Regular φ e) (inj φ e t).denom from
    by simpa only [map_mul, project_poly, ht, zero_mul] using congrArg (project φ e he) h
  apply inj_injective φ e
  simpa only [inj_poly, map_mul] using
    (div_eq_iff (RatFunc.algebraMap_ne_zero (inj φ e t).denom_ne_zero)).mp (RatFunc.num_div_denom (inj φ e t))

end
end Four.GS
