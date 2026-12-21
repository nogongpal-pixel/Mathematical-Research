import PPSevenPositive
import PPInverseMoment

namespace Four.Tower.PrimePower
open Finset Centered
variable {p : ℕ} [Fact p.Prime]

/-- Jha §10(4), formula VII, for all primes p>5 and positive exponents. -/
theorem seven_bernoulli (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r) :
    Congruent p (2*r+4) (total t7 (p^r)) ((p:ℚ)^(2*r)*(1-bernoulliTerm p)) := by
  apply Pfaff.seven_of_negative h5 hr
  simpa only [negSign,Int.cast_one,mul_one] using
    negative_bernoulli_of_moment .VII h5 (inverse_moment_bernoulli h5)

end Four.Tower.PrimePower
