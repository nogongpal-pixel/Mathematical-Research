import PPInverseMomentCore
import PPAltHalfResult
import PPAltTail

namespace Four.Tower.PrimePower
variable {p : ℕ} [Fact p.Prime]

/-- Sun's inverse-square central-binomial cubic moment at every prime p>5. -/
theorem inverse_moment_bernoulli (h5 : 5 < p) :
    inverseMoment p = -14*Rat.zmodOf p (_root_.bernoulli (p-3)) :=
  inverse_of_endpoints h5 (DualApery.alternating_half_bernoulli h5) (alt_tail h5)

end Four.Tower.PrimePower
