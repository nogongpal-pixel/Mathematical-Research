import Four.W4Mobius
import Four.W4Points

/-! Specialize the transformed denominator and the point of evaluation. -/
noncomputable section
namespace Four.WeightFour
open Finset
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
theorem at_root_ne (hp : 5 < p) {z : K} (hz : z^2 = -1) : 1 + z ≠ 0 := by
  intro h
  apply two_ne (K := K) hp
  linear_combination hz + (1-z)*h

omit [Fact p.Prime] in
theorem at_root_ratio (hp : 5 < p) {z : K} (hz : z^2 = -1) :
    (1-z)/(1+z) = -z := by
  apply (div_eq_iff (at_root_ne hp hz)).mpr
  linear_combination hz

omit [Fact p.Prime] [CharP K p] in
theorem pt_zero_kk (hp : 5 < p) (f : ℕ → K) : pt p (kk f) 0 = 0 := by
  rw [pt, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [kk]
  · intro n _ hn
    simp [zero_pow hn]

end Four.WeightFour
end
