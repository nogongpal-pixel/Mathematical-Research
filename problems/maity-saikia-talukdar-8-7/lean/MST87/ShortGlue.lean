import MST87.DissectionProof
import MST87.ShortOrbit
import MST87.ShortCheck

namespace MST87
open PowerSeries
noncomputable section

/-- All 69 finite congruences refer to the actual infinite product. -/
theorem small_initial : ShortInitial :=
  fun i hi n hn => (smallCompare _ (short_degree n i hn hi)).trans (shortCheck n i hn hi)

/-- The separate analytic input to this shorter route. It is not an axiom. -/
def ShortReduction : Prop :=
  ∀ n, coeff (18*n+17) JJ ≡ 128 * coeff n smallForm [ZMOD 512]

theorem small_congruence (red : ShortReduction) (n : ℕ) :
    t (72*n+69) ≡ 128 * coeff n smallForm [ZMOD 512] := by
  rw [show 72*n+69 = 4*(18*n+17)+1 by omega, coeff_four]
  simpa only [JJ,coeff_mk] using red n

theorem small_equivalence (red : ShortReduction) : AllIndices t ↔ ShortAll := by
  have h (k : ℕ) : t (72*k+69) ≡ 0 [ZMOD 512] ↔ coeff k smallForm ≡ 0 [ZMOD 4] := by
    have e := small_congruence red k
    rw [Int.ModEq] at e ⊢
    rw [Int.ModEq]
    omega
  constructor
  · intro H i hi n
    apply (h _).mp
    simpa only [show 72*(49*n+i)+69 = 3528*n+(72*i+69) by omega] using
      H (72*i+69) ((short_offsets _).mpr ⟨i,hi,rfl⟩) n
  · intro H B hB n
    obtain ⟨i,hi,rfl⟩ := (short_offsets _).mp hB
    rw [show 3528*n+(72*i+69)=72*(49*n+i)+69 by omega]
    exact (h _).mpr (H i hi n)

/-- Intermediate implication. The final proof in Theorem.lean needs neither input. -/
theorem conjecture_8_7_of_short_inputs
    (red : ShortReduction) (radu : ShortCriterion)
    (B n : ℕ) (hB : B = 1365 ∨ B = 2373 ∨ B = 2877) :
    t (3528*n+B) ≡ 0 [ZMOD 512] :=
  (small_equivalence red).mpr (short_extend radu small_initial) B hB n

end
end MST87
