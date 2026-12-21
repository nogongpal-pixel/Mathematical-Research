import PPEightAssembly
import PPEightCurve
import PPEightPositiveStar

namespace Four.Tower.PrimePower
open Finset Centered Pfaff
variable {p : ℕ} [hp : Fact p.Prime]

/-- Positive half of the actual VIII auxiliary row after accounting for the
curvature of the shifted numerator in the terminating Pfaff pair. -/
theorem eight_true_positive (h5 : 5 < p) :
    48*(canonicalRow p .VIII).center 1 * (∑ s ∈ range (p/2+1), (canonicalRow p .VIII).pos 1 s) =
    12-161*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  let C := (canonicalRow p .VIII).center 1
  let P := ∑ s ∈ range (p/2+1), (canonicalRow p .VIII).pos 1 s
  let B := rationalResidue p (_root_.bernoulli (p-3))
  have star := Balance.positive8_star_bernoulli h5
  rw [Balance.star8_sum h5] at star
  change 12*(4*C*(P+21*(p:R p)^3*B))=12+91*(p:R p)^3*B at star
  have hc := eight_center_cubic h5 (21*B)
  change 4*C*((p:R p)^3*(21*B))=(p:R p)^3*(21*B) at hc
  change 48*C*P=12-161*(p:R p)^3*B
  linear_combination (norm:=ring_nf) star-12*hc

theorem all_bernoulli_residues (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r) : Conclusion p r (correction p) :=
  full_of_initial_eight h5 hr (initial_row8_from_positive h5 (eight_true_positive h5))

/-- The prime-power congruence requested for VII in Jha §10(4), together with
the companion congruences for VIII and IX, for all primes p>5 and positive r. -/
theorem jha_prime_powers (p r : ℕ) (prime : p.Prime) (h5 : 5 < p) (hr : 1 ≤ r) :
    Congruent p (2*r+4) (total t7 (p^r)) ((p:ℚ)^(2*r)*(1-bernoulliTerm p)) ∧
    Congruent p (2*r+4) (total t8 (p^r)) ((p:ℚ)^(2*r)*(13-bernoulliTerm p)) ∧
    Congruent p (2*r+4) (total t9 (p^r)) ((p:ℚ)^(2*r)*(3+3*bernoulliTerm p)) := by
  letI : Fact p.Prime := ⟨prime⟩
  exact original_statement h5 (all_bernoulli_residues h5 hr)

end Four.Tower.PrimePower
