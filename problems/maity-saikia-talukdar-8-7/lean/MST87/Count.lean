import MST87.Theorem
import MST87.Original
/-!
Statement for the set of restricted overpartitions in ordinary decreasing
order, with no padding. The marking flag is true on an overlined part.
-/
namespace MST87
noncomputable section
open Gaps

/-- Conjecture 8.7 for the cardinality of the original finite set. -/
theorem conjecture_8_7_count (B n : ℕ) (hB : B = 1365 ∨ B = 2373 ∨ B = 2877) :
    ({xs : List Part | Original (3528*n+B) xs}.ncard : ℤ) ≡ 0 [ZMOD 512] := by
  rw [original_count]
  exact conjecture_8_7 B n hB

/-- Equivalent divisibility in the natural numbers. -/
theorem conjecture_8_7_dvd (B n : ℕ) (hB : B = 1365 ∨ B = 2373 ∨ B = 2877) :
    512 ∣ {xs : List Part | Original (3528*n+B) xs}.ncard := by
  have h := (conjecture_8_7_count B n hB).symm
  rw [Int.modEq_iff_dvd,sub_zero] at h
  exact_mod_cast h

end
end MST87
