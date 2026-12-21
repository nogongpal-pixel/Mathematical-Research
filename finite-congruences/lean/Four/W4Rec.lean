import Four.W4StarCore
import Four.W4Wave

/-! The four truncated transformation laws. -/
noncomputable section
namespace Four.WeightFour
open Finset Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem op_recurrence (hp : 5 < p) {a : K} (ha : a ≠ 0) (f : ℕ → K)
    {n : ℕ} (hn : n < p) :
    (a-1) * wave (tr p (op a f)) (n+1) + (a+1) * wave (tr p (op a f)) n =
    -2 * (tr p f n - lag (tr p f) n) +
    2 * (seed n + lag seed n) * (a/a^p * pt p f a) := by
  have h := star_op hp a ha f
  rw [add_mul, mul_assoc (Polynomial.C a + 1), mul_assoc (-2)] at h
  rw [show Polynomial.C a - 1 = Polynomial.C (a-1) by simp,
    show Polynomial.C a + 1 = Polynomial.C (a+1) by simp,
    show (-2:K[X]) = Polynomial.C (-2:K) by rw [map_neg, map_ofNat]] at h
  have e := congrArg (fun P : K[X] => P.coeff n) h
  simp only [coeff_add, boundary_coeff _ hn, coeff_C_mul, dstar_wave, dstar_lag] at e
  rw [sub_mul 1 X, one_mul, coeff_sub, xcoeff_lag] at e
  exact e

omit [Fact p.Prime] in
theorem two_ne (hp : 5 < p) : (2:K) ≠ 0 := by
  exact_mod_cast (Weight.castNZ (K := K) (by decide : 0 < 2) (by omega : 2 < p))

end Four.WeightFour
end
