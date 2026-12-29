import WeightFactorial

/-!
# A sufficient initial entropy inequality for the lower bound

The data in `EnergyAt` are the initial density, its diagonal loads,
integer powers, factorials and an arbitrary numerical target. In
particular the criterion has no enumeration of paths or events. The
falling time product satisfies `falling_fact` exactly.
-/
namespace QueensGreedy
open QueensGrowth QueensPerm
open QueensWalk (weightedProduct)

variable {k m : Nat} {c : Int} {f : Density k}

def EnergyAt (f : Density k) (c : Int) (m P : Nat) : Prop :=
  (P * fact (steps k) ^ (8*m))^(k*f.D) *
      (baseEnergy f * cost f c) ^ (8*m) ≤
    (2^(k/4) * (2^k)^(8*m))^(k*f.D) *
      (floorProduct f ^ sumW f * fact (k*f.D)^(4*k)) ^ (8*m)

/-- Strictness of the diagonal capacities is unnecessary for this
algebraic implication. It matters for the analysis of the walk. -/
theorem energy_paid {P : Nat} (hk : 0 < k) (hc : c=0 ∨ c=1) (h : EnergyAt f c m P) :
    (P * fact (steps k) ^ (8*m))^(k*f.D) *
      weightedProduct k (reference f) (base f) ^ (8*m) ≤
    (2^(k/4)*(2^k)^(8*m))^(k*f.D) *
      weightedProduct k (reference f) (lower f c) ^ (8*m) := by
  have paid : floorProduct f ^ sumW f * fact (k*f.D)^(4*k) ≤
      weightedProduct k (reference f) (lower f c) * cost f c := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ (residual_ratio hk hc f)) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (lower_product hc f)
  rw [base_product]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 8*m) (cost_pos hk f c))
  rw [Nat.mul_assoc, Nat.mul_assoc _ (_ ^ (8*m)) (_ ^ (8*m)), ← Nat.mul_pow,
    ← Nat.mul_pow (weightedProduct _ _ _)]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left paid _))

def EnergyBound (f : Density k) (c : Int) (m : Nat) := EnergyAt f c m (target k c m)

theorem ideal_of_energy (hk : 0 < k) (hc : c=0 ∨ c=1) (h : EnergyBound f c m) :
    Ideal f c m := energy_paid hk hc h

theorem marginal_of_energy (hc : c=0 ∨ c=1) (large : 2^(192*m) ≤ k)
    (acc : Accuracy f c) (energy : EnergyBound f c m) (fail : Rare f c) :
    MarginalEstimate k c m :=
  explicit_marginal large acc (ideal_of_energy
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large) hc energy) fail

#print axioms marginal_of_energy
end QueensGreedy
