import PPCancelP
import PPFirstWeightBern

namespace Four.Tower.DualApery
open Finset Four.Tower.Harmonic Four.Tower.PrimePower
variable {p : ℕ} [hp : Fact p.Prime]

/-- The alternating single-binomial sum on the lower half, modulo p². -/
theorem alternating_half_bernoulli (h5 : 5<p) :
    (p:R p)^2 ∣ 15*(∑ i∈range (p/2),(-1:R p)^(i+1)*((i+1).centralBinom:R p)*qinv p i^2) -
      56*(p:R p)*rationalResidue p (_root_.bernoulli (p-3)) := by
  apply cancel_tower_prime (by decide)
  obtain ⟨a,ha⟩ := alternating_half (p:=p) h5
  obtain ⟨b,hb⟩ := weight_zero_bernoulli (p:=p) h5
  refine ⟨a-12*b,?_⟩
  linear_combination (norm:=ring_nf) ha-12*hb

end Four.Tower.DualApery
