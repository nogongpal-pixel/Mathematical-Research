module

public import MirrorPeriods.Walk.Steps
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Symmetric Laurent polynomials with uniform weights
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace MirrorPeriods.Walk

abbrev Poly := AddMonoidAlgebra ℚ Z
variable {n : ℕ}

def mono (x : Z) : Poly := AddMonoidAlgebra.single x 1

def mass (n : ℕ) : ℚ := (Fintype.card (Outcome n) : ℚ)⁻¹

def law (b : Bits n) : Poly := mass n • (∑ p, mono (step b p))

theorem mass_pos (n : ℕ) : 0 < mass n := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem law_apply (b : Bits n) (x : Z) :
    (law b).coeff x = if x ∈ Set.range (step b) then mass n else 0 := by
  simp only [law, mono, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hx : x ∈ Set.range (step b)
  · obtain ⟨p, rfl⟩ := hx
    simp [(step_injective b).eq_iff]
  · have hn (p : Outcome n) : step b p ≠ x := fun h => hx ⟨p, h⟩
    simp [hx, hn]

theorem support_law (b : Bits n) :
    (law b).coeff.support = univ.image (step b) := by
  ext x
  simp only [Finsupp.mem_support_iff, law_apply, mem_image, mem_univ, true_and]
  rw [← Set.mem_range, ite_ne_right_iff, and_iff_left (mass_pos n).ne']

theorem support_set (b : Bits n) :
    ((law b).coeff.support : Set Z) = Set.range (step b) := by simp [support_law]

def SymmetricLaw (P : Poly) : Prop :=
  (∀ x : Z, 0 ≤ P.coeff x) ∧ (∑ x ∈ P.coeff.support, P.coeff x) = 1 ∧
  (∀ x : Z, P.coeff (-x) = P.coeff x)

theorem normalized (b : Bits n) : ∑ x ∈ (law b).coeff.support, (law b).coeff x = 1 := by
  rw [support_law, sum_image (step_injective b).injOn]
  simp only [law_apply, Set.mem_range_self, ite_true, sum_const, card_univ, nsmul_eq_mul, mass]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem symmetric (b : Bits n) : SymmetricLaw (law b) := by
  refine ⟨fun x => ?_, normalized b, fun x => ?_⟩
  · rw [law_apply]
    exact iteInduction (fun _ => (mass_pos _).le) (fun _ => le_rfl)
  have hn : -x ∈ Set.range (step b) ↔ x ∈ Set.range (step b) :=
    ⟨fun h => by simpa using neg_mem h, neg_mem⟩
  simp only [law_apply, hn]

theorem uniform (b : Bits n) :
    (law b).coeff.support.card = 2 * 3^(n+2) ∧
    (∀ x ∈ (law b).coeff.support, (law b).coeff x = mass n) ∧
    AddSubgroup.closure ((law b).coeff.support : Set Z) = ⊤ := by
  rw [support_set]
  refine ⟨?_, fun x hx => ?_, generates b⟩
  · rw [support_law, card_image_of_injective _ (step_injective b), card_univ, outcome_card]
  · rw [law_apply, ite_eq_left (show x ∈ Set.range (step b) by simpa [← support_set] using hx)]

end MirrorPeriods.Walk
