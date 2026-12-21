import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bessel coefficients for the ladder box, Section 7

With v = 2√y, the coefficient of y^m in I_j(v)/(√y)^j is
1/(m! (m+j)!). We compute the Cauchy products of these sequences by finite
sums. All identities are coefficientwise, with no convergence assumptions.
-/

noncomputable section

namespace LadderBox

open Finset

/-- Coefficient of the regular part of I_j. -/
def besselTerm (j m : ℕ) : ℝ :=
  1 / ((m.factorial : ℝ) * (m+j).factorial)

/-- The coefficient at y^n after stripping both leading powers of √y. -/
def besselProduct (a b n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, besselTerm a p.1 * besselTerm b p.2

/-- General convolution, valid for all pairs of nonnegative Bessel orders. -/
theorem besselProduct_eq (a b n : ℕ) :
    besselProduct a b n =
      (((n+b)+(n+a)).choose n : ℝ) / ((n+b).factorial * ((n+a).factorial : ℝ)) := by
  rw [besselProduct, Nat.add_choose_eq, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_congr rfl]
  rintro ⟨i, k⟩ h
  have hik : i + k = n := mem_antidiagonal.mp h
  rw [besselTerm, besselTerm, Nat.cast_mul,
    Nat.cast_choose ℝ (show i ≤ n+b by omega), Nat.cast_choose ℝ (show k ≤ n+a by omega),
    show n+b-i = k+b by omega, show n+a-k = i+a by omega]
  field_simp [Nat.factorial_ne_zero]

/-- The coefficient a_n in the paper. -/
def besselA (n : ℕ) : ℝ := (n+n).factorial / (n.factorial : ℝ)^4

/-- The leading ladder coefficient C_n. -/
def besselC (n : ℕ) : ℝ := 4^n / (n.factorial : ℝ)^2

/-- Multiplication by v^(a+b) restores integer powers of y, with a
factor of 2^(a+b) and a shift by a+b in the product. -/
def scaledProduct (a b n : ℕ) : ℝ :=
  if a+b ≤ n then 2^(a+b) * besselProduct a b (n-(a+b)) else 0

/-- Coefficient at y^n in v^j I_j(2v). -/
def scaledDouble (j n : ℕ) : ℝ :=
  if j ≤ n then 4^n * besselTerm j (n-j) else 0

/-- Coefficient in I_0(v)^2. -/
theorem bessel_I00 (n : ℕ) : scaledProduct 0 0 n = besselA n := by
  simp only [scaledProduct, Nat.add_zero, Nat.zero_le, if_true, pow_zero,
    one_mul, Nat.sub_zero, besselProduct_eq, Nat.cast_add_choose, besselA]
  field_simp [Nat.factorial_ne_zero]

/-- Coefficient in v I_0(v) I_1(v). -/
theorem bessel_I01 (n : ℕ) : scaledProduct 0 1 n = n * besselA n := by
  cases n with
  | zero => simp [scaledProduct]
  | succ k =>
    simp only [scaledProduct, Nat.zero_add, Nat.add_zero,
      Nat.le_add_left, if_true, Nat.add_sub_cancel, pow_one, besselProduct_eq,
      show k+1+k = k+(k+1) by omega, Nat.cast_add_choose, besselA,
      show k+1+(k+1) = (k+(k+1))+1 by omega, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [Nat.factorial_ne_zero]
    ring

/-- Coefficient in v² I_1(v)², including the zero at n=1. -/
theorem bessel_I11 (m : ℕ) :
    scaledProduct 1 1 (m+1) = 4 * (m : ℝ) / (m+1) * besselA m := by
  cases m with
  | zero => simp [scaledProduct]
  | succ k =>
    simp only [scaledProduct, show 1+1 ≤ k+1+1 by omega, if_true,
      show k+1+1-(1+1) = k by omega, besselProduct_eq,
      Nat.cast_choose ℝ (show k ≤ k+1+(k+1) by omega),
      show k+1+(k+1)-k = k+1+1 by omega, besselA, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.factorial_ne_zero]
    ring

/-- Coefficient in v^j J_j for all orders and all n, including n < j. -/
theorem bessel_J (j n : ℕ) :
    scaledDouble j n = n.descFactorial j * besselC n := by
  by_cases hj : j ≤ n
  · rw [scaledDouble, if_pos hj, besselTerm, Nat.sub_add_cancel hj, besselC,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_choose ℝ hj]
    field_simp [Nat.factorial_ne_zero]
  · simp [scaledDouble, hj, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hj)]

/-- Coefficient in the derivative with respect to v of v² I_0(v) I_1(v).
For each n differentiate the term v y^n = v^(2n+1) / 4^n, then express
the result as a coefficient of y^n. -/
def besselDerivative (n : ℕ) : ℝ :=
  4^n * (Polynomial.derivative
    (Polynomial.monomial (2*n+1) (scaledProduct 0 1 n / 4^n))).coeff (2*n)

theorem bessel_derivative (n : ℕ) :
    besselDerivative n = (2*n+1) * n * besselA n := by
  rw [besselDerivative, Polynomial.derivative_monomial_succ,
    Polynomial.coeff_monomial_same, bessel_I01, Nat.cast_mul, Nat.cast_two]
  field_simp

/-- Ratio a_(m+1) / a_m, in multiplicative form. -/
theorem besselA_succ (m : ℕ) :
    besselA (m+1) = 2 * (2*(m:ℝ)+1) / (m+1)^3 * besselA m := by
  simp only [besselA, show m+1+(m+1) = m+m+1+1 by omega, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.factorial_ne_zero]
  ring

/-- Coefficient of ε³ y^(m+1). The left side applies q = -ε and the
stated reciprocal gamma expansion to (1), with C_n T = a_n and
C_n n U = a_(n-1). The right side uses the Bessel formula of Section 7.
H, L and the two zeta values can be arbitrary real numbers. -/
theorem bessel_cubic (m : ℕ) (H L z₂ z₃ : ℝ) :
    let n := (m : ℝ)+1
    let c := besselC (m+1)
    let a := besselA (m+1);
    -(besselA m * (2*H - (2*n^2-2*n-1)/n*z₂*L + 2*(2*n^2-1)/n^2*z₃)
      + c*n*(n^2-6*n+19)/6*z₃)
      + (n*z₂/2) * (n*a*L) + 7*n*z₃/3*c =
    -(4*scaledProduct 0 0 m*H
      - z₂*(4*scaledProduct 0 1 m + scaledProduct 1 1 (m+1))*L
      + z₃/3*(scaledDouble 3 (m+1) - 3*scaledDouble 2 (m+1)
        + 6*(scaledProduct 1 1 (m+1) + scaledProduct 0 1 (m+1))))/2 := by
  simp only [bessel_I00, bessel_I01, bessel_I11, bessel_J,
    Nat.succ_descFactorial_succ m 2, Nat.cast_mul, Nat.cast_descFactorial_two,
    Nat.cast_add, Nat.cast_one, besselA_succ]
  field_simp
  ring

/-- Coefficient of ε² y^n, including the quadratic gamma correction. -/
theorem bessel_quadratic (n : ℕ) (z₂ : ℝ) :
    ((n:ℝ)*(n-2)/2*besselC n - (2*n+1)*n*besselA n)*z₂ +
      (n*z₂/2)*besselC n =
      z₂/2*(scaledDouble 2 n - 2*besselDerivative n) := by
  rw [bessel_J, Nat.cast_descFactorial_two, bessel_derivative]
  ring

/-- Conversion C_n T = a_n. -/
theorem bessel_CT (n : ℕ) :
    besselC n * (((2*n).choose n : ℝ) / 4^n) = besselA n := by
  rw [besselC, besselA, two_mul, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

/-- Conversion C_n n U = a_(n-1) with n=m+1. -/
theorem bessel_CnU (m : ℕ) :
    besselC (m+1) * (((2*(m+1)).choose (m+1) : ℝ) / 4^(m+1)) *
      ((m:ℝ)+1)^3 / (2*(2*m+1)) = besselA m := by
  rw [bessel_CT, besselA_succ]
  field_simp

end LadderBox

end
