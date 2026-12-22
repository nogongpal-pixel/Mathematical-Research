import Four.SZMain
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # A concrete fourth root in the field of order p² -/

namespace Four.SZ
variable {p : ℕ} [Fact p.Prime]

/-- The primitive component exists in the field used in Proposition 5.3. -/
theorem finite_field (hp : 7 < p) (hp4 : p % 4 = 3) :
    ∃ i : GaloisField p 2, i^2 = -1 ∧ IsPrimitiveRoot i 4 ∧ residual p i = 0 := by
  letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hs : IsSquare (-1 : GaloisField p 2) := by
    rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card,
      GaloisField.card p 2 (by decide), sq, Nat.mul_mod, hp4]
    decide
  obtain ⟨i, he⟩ := hs
  have hi : i^2 = -1 := by rw [sq, ← he]
  have hn : (-1 : GaloisField p 2) ≠ 1 :=
    Ring.neg_one_ne_one_of_char_ne_two (by rw [ringChar.eq (GaloisField p 2) p]; omega)
  have hf : i^4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hi]; norm_num
  have ho : IsPrimitiveRoot i 4 := by
    apply IsPrimitiveRoot.mk_of_lt i (by decide) hf
    intro l hl hl4 h
    apply hn
    rw [← hi]
    interval_cases l
    · rw [pow_one] at h
      rw [h, one_pow]
    · exact h
    · rw [show 4 = 3 + 1 by decide, pow_succ, h, one_mul] at hf
      rw [hf, one_pow]
  exact ⟨i, hi, ho, sub_eq_zero.mpr (singer_zhao hp hp4 hi)⟩

end Four.SZ
