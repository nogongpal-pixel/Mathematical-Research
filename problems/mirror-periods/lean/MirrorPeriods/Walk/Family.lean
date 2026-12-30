module

public import MirrorPeriods.Walk.Real

/-!
# Belmans–Galkin–Mukhopadhyay, Question 6.10, and a fixed-dimensional strengthening

For every n there are 2^n different real-linear shapes in dimension three
having the same entire sequence of return probabilities. All the walks
are symmetric, uniform, generate the full lattice and have twelve vertices.
The case n = 1 already gives a negative answer to Question 6.10.
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Walk

def SameShape (P Q : RealPoly) : Prop := ∃ e : E ≃ₗ[ℝ] E, e '' body P = body Q

def Regular (n : ℕ) (P : RealPoly) : Prop :=
  BGM P ∧ P.coeff.support.card = 2 * 3^(n+2) ∧
  (∀ x ∈ P.coeff.support, P.coeff x = (2 * 3^(n+2) : ℝ)⁻¹) ∧
  AddSubgroup.closure (P.coeff.support : Set Z) = ⊤ ∧
  ((body P).extremePoints ℝ).ncard = 12

theorem regular {n : ℕ} (b : Bits n) : Regular n (W b) := by
  rw [Regular, support_W, body_W]
  refine ⟨is_walk b, (uniform b).1, fun x hx => ?_, (uniform b).2.2, twelve b⟩
  norm_num [coeff_W, (uniform b).2.1 x hx, mass, outcome_card]

theorem shape_iff {n : ℕ} (b c : Bits n) : SameShape (W b) (W c) ↔ b = c := by
  simp only [SameShape, body_W]
  exact ⟨fun ⟨e, h⟩ => recover e h, fun h => h ▸ ⟨LinearEquiv.refl ℝ E, Set.image_id' _⟩⟩

/-- The common period sequence and the support size may depend on n. -/
theorem large_family (n : ℕ) :
    ∃ f : Fin (2^n) → RealPoly, (∀ i, Regular n (f i)) ∧
      (∀ i j, returns (f i) = returns (f j)) ∧
      (∀ i j, SameShape (f i) (f j) ↔ i = j) := by
  let e : Bits n ≃ Fin (2^n) := Fintype.equivFinOfCardEq (by simp [Bits])
  exact ⟨fun i => W (e.symm i), fun _ => regular _, fun _ _ => returns_W _ _,
    fun _ _ => (shape_iff _ _).trans e.symm.injective.eq_iff⟩

/-- The universal assertion in Question 6.10 already fails on the lattice ℤ³. -/
theorem not_question_6_10 :
    ¬ ∀ P Q : RealPoly, BGM P → BGM Q → returns P = returns Q → SameShape P Q := by
  intro h
  obtain ⟨f, hr, ht, hs⟩ := large_family 1
  exact (by decide : (0 : Fin (2^1)) ≠ 1)
    ((hs 0 1).mp (h _ _ (hr 0).1 (hr 1).1 (ht 0 1)))

end MirrorPeriods.Walk
