import Four.WeightMobius
import Four.WeightSums

/-! Jha §10(3). The target is the additional relation with the Fermat quotient
and depth-one residue-class sums evaluated in characteristic p. -/
namespace Four.Weight

/-- The missing weight-three relation at level four, with no algebraic extension
or auxiliary polynomial assumptions in the statement. -/
theorem weight_three (K : Type*) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : 7 < p) (hp4 : p%4 = 3) :
    let q : K := ((2^(p-1)-1)/p : ℕ)
    let A := colour (triangle p) (wx K)
    A 0 1 + A 0 0 / 3 = -3/4 * q * Z K p 2 1 + 11/7 * Z K p 3 1 := by
  have h2 : (2:K) ≠ 0 := castNZ (p:=p) (k:=2) (by decide) (by omega)
  have h3 : (3:K) ≠ 0 := castNZ (p:=p) (k:=3) (by decide) (by omega)
  have h7 : (7:K) ≠ 0 := castNZ (p:=p) (k:=7) (by decide) (by omega)
  exact elimination _ _ _ _ h2 h3 h7 (ws_reflect K hp4) (ws_halve K hp4)
    (ws_even K hp hp4) (ws_total K hp hp4) (ws_yr K hp4) (ws_stuffle K p)
    (ws_triangle K hp4) (ws_distribution K hp4)
    (mixed K hp4 (ws_reflect K hp4) (ws_total K hp hp4))

open Finset

/-- The same congruence in ZMod p, with every finite sum and denominator explicit. -/
theorem weight_three_zmod {p : ℕ} [Fact p.Prime] (hp : 7 < p) (hp4 : p%4=3) :
    let q : ZMod p := ((2^(p-1)-1)/p : ℕ)
    let T (s : ℕ) := ∑ j ∈ Ico 1 p, ∑ k ∈ Ico (j+1) p,
      if j%4=0 ∧ k%4=s then 1 / ((j:ZMod p) * (k:ZMod p)^2) else 0
    let D (a : ℕ) := ∑ j ∈ Ico 1 p with j%4=1, 1 / (j:ZMod p)^a
    T 1 + T 0 / 3 = -3/4 * q * D 2 + 11/7 * D 3 := by
  simpa only [colour, sum_rows, Z, sum_filter, slot, wx, one_div, mul_inv, inv_pow] using
    weight_three (ZMod p) hp hp4

end Four.Weight
