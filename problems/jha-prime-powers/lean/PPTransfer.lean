import PPTransferCore
import PPAux
import PPConcreteData
import PPCenterScale
import PPNonzero

/-! Unconditional reduction of the prime-power sums to the prime-level sums. -/
namespace Four.Tower.PrimePower
open Four.Tower Centered
variable {p : ℕ} [hp : Fact p.Prime]

theorem same_level (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r) (j : Kind) :
    rowDigit p r j = rowDigit p 1 j :=
  same_level_of_products h5 hr (harmonic_aux h5)
    (fun i => canonical_product_data i h5 (Centre.canonical_scale h5 i)) j

/-- No prime-level congruence is used in this lifting theorem. -/
theorem prime_power_transfer (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r) (j : Kind) :
    Congruent p (2*r+4) (total (summand j) (p^r))
      ((p:ℚ)^(2*(r-1)) * total (summand j) p) :=
  transfer_of_same h5 hr j (same_level h5 hr j)

/-- The case r=1 implies the complete tower. -/
theorem bernoulli_lift (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r)
    (initial : Conclusion p 1 (correction p)) : Conclusion p r (correction p) :=
  conclusion_of_same h5 hr (same_level h5 hr) initial

theorem tower_iff_initial (h5 : 5 < p) :
    (∀ r, 1 ≤ r → Conclusion p r (correction p)) ↔ Conclusion p 1 (correction p) :=
  ⟨fun h => h 1 le_rfl, fun h _ hr => bernoulli_lift h5 hr h⟩

theorem bernoulli_at_seven (r : ℕ) (hr : 1 ≤ r) : Conclusion 7 r (correction 7) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact bernoulli_lift (by decide) hr initial_seven

theorem bernoulli_at_eleven (r : ℕ) (hr : 1 ≤ r) : Conclusion 11 r (correction 11) := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact bernoulli_lift (by decide) hr bernoulli_truncation_11_1

theorem bernoulli_at_thirteen (r : ℕ) (hr : 1 ≤ r) : Conclusion 13 r (correction 13) := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact bernoulli_lift (by decide) hr bernoulli_truncation_13_1

end Four.Tower.PrimePower
