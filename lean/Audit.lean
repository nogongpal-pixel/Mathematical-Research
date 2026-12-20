import Jha

-- A separate, direct statement of the target using only standard library
-- and Mathlib names. No local operator or hypothesis occurs in this type.
example : HasSum (fun k : ℕ =>
    (-1 : ℝ) ^ (k + 1) *
      (566 * ((k:ℝ) + 1)^2 - 445 * ((k:ℝ) + 1) + 89) *
      (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) /
    (((k:ℝ) + 1)^4 * (2 * ((k:ℝ) + 1) - 1) * (3 * ((k:ℝ) + 1) - 1) *
      (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)^3)) (-2 * Real.pi^4 / 5) := by
  simpa only [Nat.cast_add, Nat.cast_one] using Jha.equation_nine

#check Jha.equation_nine
#print axioms Jha.equation_nine
#print axioms Jha.wz
#print axioms Jha.G_one
#print axioms Jha.F_bound
#print axioms Jha.G_top
#print axioms Jha.telescope
#print axioms Jha.first_sum
