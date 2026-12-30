module

public import MirrorPeriods.Coefficient
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Rat

/-!
# The negative coefficient survives exponentiation

Every nonzero term of the logarithm has positive degree in the second
variable of row 3. Hence each coefficient of the exponential is a finite sum.
-/
@[expose] public section
noncomputable section
open MvPowerSeries
namespace MirrorPeriods.BS

def naive : Series := fun k => ∑' n : ℕ, coeff k (logNaive ^ n) / (n.factorial : ℚ)

theorem vanish (k : Exponent) (n : ℕ) (h : k 5 < n) :
    coeff k (logNaive ^ n) = 0 := by
  induction n generalizing k with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs : p.1 5 + p.2 5 = k 5 :=
      congrArg (fun u : Exponent => u 5) (Finset.mem_antidiagonal.mp hp)
    by_cases h₁ : p.1 5 < n
    · rw [ih _ h₁, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [logNaive, coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have ht : q.1 5 + q.2 5 = p.2 5 :=
      congrArg (fun u : Exponent => u 5) (Finset.mem_antidiagonal.mp hq)
    have hz : q.1 5 = 0 := by omega
    simp [coeff_apply, φ₃₁, hz]

theorem exponential_coeff (k : Exponent) : coeff k naive =
    ∑ n ∈ Finset.range (k 5 + 1), coeff k (logNaive ^ n) / (n.factorial : ℚ) := by
  refine tsum_eq_sum fun n hn => ?_
  rw [vanish k n (not_lt.mp (mt Finset.mem_range.mpr hn)), zero_div]

theorem naive_coefficient : coeff m naive = -4 := by
  rw [exponential_coeff, show m 5 = 1 from rfl]
  have hm : m ≠ 0 := fun h => one_ne_zero (α := ℕ) (congrArg (fun k : Exponent => k 5) h)
  simp [Finset.sum_range_succ, coeff_one, hm, log_coefficient]

theorem counterexample :
    (∀ x : Lattice, ∃ k : Index → ℤ, ∑ i, k i • v i = x) ∧
    IsFano delta ∧ V m = 0 ∧ coeff m logNaive = -4 ∧ coeff m naive = -4 :=
  ⟨spans, fano, in_kernel, log_coefficient, naive_coefficient⟩

end MirrorPeriods.BS
