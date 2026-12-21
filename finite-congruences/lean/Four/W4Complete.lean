import Four.W4Original
import Four.W4IndependentRank
import Four.W4IndependentSix

/-! # Jha §10 (3), weight four

The three identities use the original residues modulo four. The ranks
refer to the projected elementary matrix of Section 6 and its enlargement
by the three displayed equations. They are assertions about these finite
matrices. They do not require an independence conjecture for harmonic sums.
-/

namespace Four.WeightFour
open Projection

/-- One new double and two new triple relations at every prime p > 5.
The last six equalities record the ranks before and after adjoining them. -/
theorem jha_weight_four {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    let r := -(p : ZMod 4)
    4 * T p 1 3 2 0 = 2 * T p 1 3 0 0 - Z p 4 r ∧
    36 * U p 1 1 2 r 2 r =
      -4 * U p 1 1 2 0 0 0 - 2 * T p 1 3 0 0 + 2 * Z p 4 r - Z p 2 r ^ 2 ∧
    72 * U p 1 1 2 r 2 (-r) =
      40 * U p 1 1 2 0 0 0 + 32 * T p 1 3 0 0 + Z p 4 r + 10 * Z p 2 r ^ 2 ∧
    systemRank (ZMod p) 240 false = 235 ∧ systemRank (ZMod p) 240 true = 238 ∧
    systemRank (ZMod p) 192 false = 189 ∧ systemRank (ZMod p) 192 true = 191 ∧
    doubleRank (ZMod p) false = 46 ∧ doubleRank (ZMod p) true = 47 := by
  obtain ⟨hd, hu, hv⟩ := weight_four_original hp
  exact ⟨hd, hu, hv, projected_ranks_prime hp⟩

end Four.WeightFour
