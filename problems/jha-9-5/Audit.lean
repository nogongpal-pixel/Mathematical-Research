import Jha.Congruence

-- A direct check in ℚ. The denominator condition rules out treating
-- division by zero in a finite field as a valid reduction.
example (p : ℕ) (hp : Nat.Prime p) (h : p > 5) :
    let S := ∑ k ∈ Finset.range ((p-1)/2), let t := k + 1
      (-1 : ℚ)^t * (566 * (t:ℚ)^2 - 445*t + 89) * (Nat.choose (3*t) t : ℚ) /
        ((t:ℚ)^4 * (2*t - 1) * (3*t - 1) * (Nat.choose (2*t) t : ℚ)^3)
    (p : ℤ) ∣ S.num ∧ ¬ p ∣ S.den :=
  Jha.conjecture_9_5 p hp h

#check Jha.conjecture_9_5
#print axioms Jha.conjecture_9_5
#print axioms Jha.C.wz
#print axioms Jha.C.reflected
#print axioms Jha.C.grid
#print axioms Jha.C.boundary
#print axioms Jha.C.rational_congruence
