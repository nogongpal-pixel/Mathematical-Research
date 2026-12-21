import TowerHarmonicField
import PPLehmerBridge

/-! The two weighted harmonic block sums in the normalized prime-power induction. -/
namespace Four.Tower.PrimePower
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem harmonic_aux (h5 : 5 < p) :
    Aux p (logApprox p) (weight₀ p) (weight₁ p) :=
  Harmonic.weighted_aux h5 (lehmer_half h5) (half_square_zero h5)

theorem weighted_sum_first (h5 : 5 < p) :
    (p:R p)^2 ∣ (∑ i ∈ range (p/2), weight₀ p i) - 2*logApprox p :=
  (harmonic_aux h5).harmonic₀

theorem weighted_sum_second (h5 : 5 < p) :
    (p:R p) ∣ (∑ i ∈ range (p/2), weight₁ p i) - 2*(logApprox p)^2 :=
  (harmonic_aux h5).harmonic₁

end Four.Tower.PrimePower
