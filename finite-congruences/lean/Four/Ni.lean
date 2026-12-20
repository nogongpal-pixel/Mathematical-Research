import Four.NiBase
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The finite telescoping proof of the row reduction in Ni's Conjecture 3.1. -/
namespace Four.Ni
open Finset
variable {R : Type*} [CommRing R]

/-- The square factors deform exactly at a square-zero perturbation. -/
lemma deform (q Q x : R) (m : ℕ) (hQ : q^2 = Q) (hx : x*Q^m = 1)
    (hs : (1-q*Q^m)^2 = 0) (j : ℕ) :
    poch Q q j ^ 2 = poch Q x j * poch Q (Q^(m+1)) j := by
  have hsum : x + Q^(m+1) = 2*q := by
    rw [pow_succ]
    linear_combination x*hs + (2*q - q^2*Q^m)*hx - Q^m*hQ
  have hmul : x * Q^(m+1) = q^2 := by rw [pow_succ, ← mul_assoc, hx, one_mul, hQ]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (1-q*Q^j)^2 = (1-x*Q^j)*(1-Q^(m+1)*Q^j) := by
      linear_combination Q^j*hsum - (Q^j)^2*hmul
    rw [poch_succ, mul_pow, ih, h, poch_succ, poch_succ]
    ring

lemma poch_pair (q Q : R) (hQ : q^2 = Q) (j : ℕ) :
    poch Q q j * poch Q (-q) j = poch (Q^2) Q j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (1-q*Q^j)*(1- -q*Q^j) = 1-Q*(Q^2)^j := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      linear_combination -(Q^j)^2*hQ
    rw [poch_succ, poch_succ, poch_succ, mul_mul_mul_comm, ih, h]

private lemma inv_step (Q : R) (u : ℕ → R) (i : ℕ)
    (hi : poch Q Q i * u i = 1) (hi' : poch Q Q (i+1) * u (i+1) = 1) :
    (1-Q^(i+1)) * u (i+1) = u i := by
  rw [poch_succ, ← pow_succ'] at hi'
  linear_combination u i * hi' - ((1-Q^(i+1))*u (i+1)) * hi

private def core (q Q : R) (u : ℕ → R) (i j : ℕ) :=
  poch Q q (i+j) * poch Q q i * u i^2

private def cert (q Q : R) (u : ℕ → R) (j : ℕ) : ℕ → R
  | 0 => 0
  | i+1 => poch Q q (i+1+j) * poch Q q (i+1) * u i^2

private lemma cert_left (q Q : R) (u : ℕ → R) (i j : ℕ)
    (hu : ∀ k ≤ i, poch Q Q k * u k = 1) :
    cert q Q u j i = (1-Q^i)^2 * core q Q u i j := by
  cases i with
  | zero => simp [cert]
  | succ i =>
    have h := inv_step Q u i (hu i (Nat.le_succ i)) (hu _ le_rfl)
    simp only [cert, core]
    rw [← h, mul_pow]
    ring

private lemma cert_right (q Q : R) (u : ℕ → R) (i j : ℕ) :
    cert q Q u j (i+1) = (1-q*Q^j*Q^i)*(1-q*Q^i) * core q Q u i j := by
  simp only [cert, core, show i+1+j=i+j+1 by omega, poch_succ, pow_add]
  ring

private lemma cert_zero (q Q : R) (u : ℕ → R) (m j : ℕ)
    (hs : (1-q*Q^m)^2 = 0) : cert q Q u j (m+1) = 0 := by
  have h : poch Q q (m+1+j) * poch Q q (m+1) = 0 := by
    induction j with
    | zero =>
      rw [Nat.add_zero, ← sq, poch_succ, mul_pow, hs, mul_zero]
    | succ j ih =>
      rw [← Nat.add_assoc, poch_succ Q q (m+1+j), mul_right_comm, ih, zero_mul]
  rw [cert, h, zero_mul]

private lemma telescope_term (q Q : R) (u : ℕ → R) (i j : ℕ) (hQ : q^2 = Q)
    (hu : ∀ k ≤ i, poch Q Q k * u k = 1) :
    (1-Q^(j+1))*(core q Q u i (j+1)*Q^i) - (1-q*Q^j)^2*(core q Q u i j*Q^i) =
    q*Q^j * (cert q Q u j (i+1) - cert q Q u j i) := by
  have hj : core q Q u i (j+1) = (1-q*Q^j*Q^i)*core q Q u i j := by
    unfold core
    rw [← Nat.add_assoc, poch_succ, pow_add]
    ring
  rw [hj, cert_right, cert_left q Q u i j hu, pow_succ]
  linear_combination Q^j * (1-q*Q^j*Q^i) * core q Q u i j * Q^i * hQ

def row (q Q : R) (u : ℕ → R) (m j : ℕ) : R :=
  ∑ i ∈ range (m+1), core q Q u i j * Q^i

private lemma row_step (q Q : R) (u : ℕ → R) (m j : ℕ)
    (hQ : q^2 = Q) (hs : (1-q*Q^m)^2 = 0)
    (hu : ∀ i ≤ m, poch Q Q i * u i = 1) :
    (1-Q^(j+1))*row q Q u m (j+1) = (1-q*Q^j)^2*row q Q u m j := by
  rw [← sub_eq_zero, row, row, mul_sum, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range (m+1), q*Q^j * (cert q Q u j (i+1) - cert q Q u j i) := by
      apply sum_congr rfl
      intro i hi
      exact telescope_term q Q u i j hQ (fun k hk => hu k (hk.trans
        (Nat.le_of_lt_succ (mem_range.mp hi))))
    _ = 0 := by rw [← mul_sum, sum_range_sub, cert_zero q Q u m j hs, cert, sub_zero, mul_zero]

lemma row_reduction (q Q : R) (u : ℕ → R) (m : ℕ)
    (hQ : q^2 = Q) (hs : (1-q*Q^m)^2 = 0)
    (hu : ∀ i ≤ m, poch Q Q i * u i = 1) (j : ℕ) (hj : j ≤ m) :
    row q Q u m j = row q Q u m 0 * (poch Q q j)^2 * u j := by
  induction j with
  | zero =>
    have h := hu 0 (Nat.zero_le _)
    simp only [poch_zero, one_mul] at h
    simp [h]
  | succ j ih =>
    have h := row_step q Q u m j hQ hs hu
    have hu' := inv_step Q u j (hu j (by omega)) (hu _ hj)
    have hc : (1-Q^(j+1))*(u (j+1)*poch Q Q j) = 1 := by
      rw [← mul_assoc, hu', mul_comm, hu _ (by omega)]
    calc
      _ = ((1-Q^(j+1))*row q Q u m (j+1)) * (u (j+1)*poch Q Q j) := by
        rw [mul_comm (1-Q^(j+1)), mul_assoc, hc, mul_one]
      _ = _ := by
        rw [h, ih (by omega), poch_succ]
        linear_combination (1-q*Q^j)^2*row q Q u m 0 * (poch Q q j)^2*u (j+1) * hu j (by omega)

/-- A factorization valid in any commutative ring satisfying the square-zero hypothesis. -/
theorem double_eq (q Q x : R) (u v : ℕ → R) (m : ℕ)
    (hQ : q^2 = Q) (hx : x*Q^m = 1) (hs : (1-q*Q^m)^2 = 0)
    (hu : ∀ j ≤ m, poch Q Q j * u j = 1) :
    doubleSum q Q u v m = row q Q u m 0 * watson Q x u v m := by
  rw [doubleSum, sum_comm, watson, mul_sum]
  apply sum_congr rfl
  intro j hj
  calc
    _ = row q Q u m j * (poch Q q j * poch Q (-q) j * u j^2 * v j * Q^j) := by
      rw [row, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [core, pow_add]
      ring
    _ = _ := by
      rw [row_reduction q Q u m hQ hs hu j (Nat.le_of_lt_succ (mem_range.mp hj)),
        deform q Q x m hQ hx hs, poch_pair q Q hQ]
      ring

/-- Ni's double sum vanishes whenever its companion Watson sum vanishes. -/
theorem ni (q Q x : R) (u v : ℕ → R) (m : ℕ)
    (hQ : q^2 = Q) (hx : x*Q^m = 1) (hs : (1-q*Q^m)^2 = 0)
    (hu : ∀ j ≤ m, poch Q Q j * u j = 1)
    (hw : watson Q x u v m = 0) : doubleSum q Q u v m = 0 := by
  rw [double_eq q Q x u v m hQ hx hs hu, hw, mul_zero]

end Four.Ni
