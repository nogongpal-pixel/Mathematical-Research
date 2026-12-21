import QProof.TailRational
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open QProof.Tail PowerSeries Finset
namespace DK72.Major
noncomputable section
def R (n : ℕ) : PowerSeries ℝ := PowerSeries.mk fun s => (B n s : ℝ) / s.factorial
def E (x : ℝ) : PowerSeries ℝ := PowerSeries.mk fun s => x^s / s.factorial
def W (n : ℕ) (x : ℝ) (r : ℕ) : ℝ := 1 + if r = 0 then x else if Even r then 2*(n:ℝ) else 0
def K (n : ℕ) (x : ℝ) : PowerSeries ℝ := PowerSeries.mk (W n x)
def A (n : ℕ) (x : ℝ) (m : ℕ) : ℝ := coeff m (R n * E x)

theorem derE (x : ℝ) : derivative ℝ (E x) = C x * E x := by
  apply PowerSeries.ext
  intro m
  simp only [coeff_derivative, coeff_C_mul, E, coeff_mk, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, pow_succ]
  have h := Nat.factorial_pos m
  field_simp

theorem kernel_id (n : ℕ) :
    K n 0 * (1-X^2) = 1 + X + X^2 * C (2*(n:ℝ)) := by
  ext j
  simp only [mul_sub, mul_one, map_sub, map_add, coeff_mul_X_pow', K,
    coeff_mk, coeff_one, coeff_X, coeff_mul_C, coeff_X_pow, W]
  match j with
  | 0 | 1 | 2 => norm_num [Nat.even_iff]
  | k+3 =>
    have e : Even (k+3) ↔ Even (k+1) := by simp only [Nat.even_iff]; omega
    simp [e, show 2 ≤ k+3 by omega]

theorem residual (n : ℕ) :
    derivative ℝ (R n) = K n 0 * R n := by
  have hnz : (1-X^2 : PowerSeries ℝ) ≠ 0 :=
    fun h => by simpa using congrArg (coeff 0) h
  apply mul_right_cancel₀ hnz
  rw [mul_right_comm (K n 0), kernel_id, mul_comm _ (R n), mul_add, mul_add, mul_one,
    ← mul_assoc (R n) (X^2), mul_sub, mul_one]
  ext j
  have sh : R n * X = R n * X^1 := by rw [pow_one]
  rw [sh]
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_derivative,
    R, coeff_mk]
  match j with
  | 0 | 1 => norm_num [Nat.factorial, (B_init n).1, (B_init n).2.1, (B_init n).2.2]
  | k+2 =>
    simp only [show 2 ≤ k+2 by omega, show 1 ≤ k+2 by omega, if_true, Nat.add_sub_cancel,
      show k+2-1=k+1 by omega, show k+2+1=k+3 by omega, B_step, Nat.factorial_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hk := k.factorial_pos
    field_simp
    ring

theorem recA (n m : ℕ) (x : ℝ) :
    ((m:ℝ)+1) * A n x (m+1) = ∑ r ∈ range (m+1), A n x (m-r) * W n x r := by
  have split : K n x = K n 0 + C x :=
    PowerSeries.ext fun i => by simp only [K, coeff_mk, map_add, coeff_C, W]; split <;> ring
  have der : derivative ℝ (R n * E x) = K n x * (R n * E x) :=
    by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derE, residual, split]; ring
  have h := congrArg (coeff m) der
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (K n x) * coeff j (R n * E x)), coeff_derivative] at h
  simpa only [K, coeff_mk, A, mul_comm] using h

