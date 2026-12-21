import Four.W4Ops

/-! # Cleared Möbius transforms of the finite primitives -/

noncomputable section
namespace Four.WeightFour
open Finset Polynomial
variable {K : Type*} [Field K] {p : ℕ}

private def moment (a : K) (f : ℕ → K) (j : ℕ) : K := (a^j)⁻¹ * pt j f a

private theorem moment_succ (a : K) (ha : a ≠ 0) (f : ℕ → K) (j : ℕ) :
    a * moment a f (j+1) = moment a f j + f j := by
  simp only [moment, pt, sum_range_succ, pow_succ]
  field_simp

private theorem weighted_step (a : K) (ha : a ≠ 0) (f : ℕ → K) (j : ℕ) :
    Polynomial.C (f j) = Polynomial.C a * Polynomial.C (moment a f (j+1)) -
      Polynomial.C (moment a f j) := by
  rw [← map_mul, moment_succ a ha, map_add, add_sub_cancel_left]

section Differential
variable [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
private theorem step_row (a : K) (ha : a ≠ 0) (f : ℕ → K) {k : ℕ} (hk : k < p) :
    ((Polynomial.C a - 1)+(Polynomial.C a + 1)*X) *
        (Polynomial.C (moment a f k) * Weight.kernel K p k) =
      (1-X) * (Polynomial.C (f k) * Weight.kernel K p k) -
      Polynomial.C a * (1+X) *
        (Polynomial.C (moment a f (k+1)) * Weight.kernel K p (k+1) -
          Polynomial.C (moment a f k) * Weight.kernel K p k) := by
  rw [weighted_step a ha f k]
  have h := Weight.adjacent (K := K) (Nat.succ_pos k) hk
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at h
  linear_combination -(Polynomial.C a * Polynomial.C (moment a f (k+1))) * h

omit [Fact p.Prime] in
private theorem differential (g f : ℕ → K) (h : ∀ k < p, g k * (k:K) = f k) :
    (1-X^2) * derivative (starP p g) = -2 * starP p f := by
  simp only [starP, derivative_sum, derivative_C_mul, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_left_comm, Weight.tker (mem_range.mp hk).le, ← h k (mem_range.mp hk), map_mul]
  ring

omit [Fact p.Prime] in
theorem star_kk (_hp : 5 < p) (f : ℕ → K) (hf : f 0 = 0) :
    (1-X^2) * derivative (starP p (kk f)) = -2 * starP p f := by
  refine differential _ _ fun k hk => ?_
  obtain _|k := k
  · simp [hf]
  exact div_mul_cancel₀ _ (Weight.castNZ (Nat.succ_pos k) hk)

private theorem moment_zero (a : K) (f : ℕ → K) : moment a f 0 = 0 := by
  simp [moment, pt]

/-- Clearing denominators commutes with the Euler operator up to a
geometric boundary term at index p. -/
theorem star_op (hp : 5 < p) (a : K) (ha : a ≠ 0) (f : ℕ → K) :
    ((Polynomial.C a - 1)+(Polynomial.C a + 1)*X) *
        ((1-X^2)*derivative (starP p (op a f))) =
      -2*(1-X)*starP p f + 2*(1+X)*(1-X^p)*Polynomial.C (a / a^p * pt p f a) := by
  have h := sum_congr (s₁ := range p) rfl (fun k hk => step_row a ha f (mem_range.mp hk))
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_range_sub (fun k => Polynomial.C (moment a f k) * Weight.kernel K p k),
    moment_zero, map_zero, zero_mul, sub_zero] at h
  have eq : Weight.kernel K p p = 1-X^p := by
    rw [Weight.kernel, Nat.sub_self, pow_zero, mul_one, sub_pow_char, one_pow]
  change ((Polynomial.C a - 1)+(Polynomial.C a + 1)*X) * starP p (moment a f) =
    (1-X)*starP p f - _ at h
  rw [show op a f = kk (moment a f) from rfl, star_kk hp _ (moment_zero a f),
    mul_left_comm, h, eq, div_eq_mul_inv, mul_assoc a, map_mul Polynomial.C a, moment]
  ring

end Differential

theorem tr_zero (_hp : 5 < p) (f : ℕ → K) : tr p f 0 = pt p f 1 := by
  simp [tr, coeff_zero_eq_eval_zero, starP, eval_finset_sum, Weight.kernel, pt]

end Four.WeightFour
end
