import ACKO.Stable
import ACKO.Bridge

/-! Recover the two partial theta recurrences from the constant Z. -/
namespace ACKO
open KS KS.Jacobi PowerSeries
noncomputable section

def denom (h : ℕ) : Series := (1-q^h)*geo (2*h)

lemma denom_mul (h : ℕ) (hh : 0 < h) : (1+q^h)*denom h = 1 := by
  rw [denom, ← mul_assoc, show (1+q^h)*(1-q^h) = 1-q^(2*h) by
    rw [Nat.mul_comm 2 h, pow_mul]
    ring]
  exact geo_mul (by omega)

lemma clear {a b x y : Series} (e : a*b = 1) (eq : a*x = a*y) : x = y := by
  simpa only [← mul_assoc, mul_comm b a, e, one_mul] using congrArg (b * ·) eq

def E (h : ℕ) : Series := q^h * (denom h * P + q^h * YY h)

lemma E_next (h : ℕ) (hh : 0 < h) (hz : Z h = (1-q)*P) :
    E (h+1) = q^h * (denom h * P - YY h) := by
  apply clear (show ((1+q^h)*(1+q^(h+1))) * (denom h * denom (h+1)) = 1 from by
    rw [mul_mul_mul_comm, denom_mul h hh, denom_mul (h+1) (by omega), one_mul])
  unfold E
  have a := denom_mul h hh
  have b := denom_mul (h+1) (by omega)
  unfold Z at hz
  simp only [pow_add q h 1, pow_one, pow_add q h 2] at hz b ⊢
  linear_combination q^h * hz + q^h * q * (1+q^h) * P * b - q^h * (1+q^h*q) * P * a

variable (hz : ∀ h : ℕ, 0 < h → Z h = (1-q)*P)
include hz

lemma E_rec (h : ℕ) (hh : 0 < h) : E h = q^h*(P-E (h+1)) := by
  rw [E_next h hh (hz h hh), E]
  linear_combination q^h * P * denom_mul h hh

lemma E_diff (h : ℕ) (hh : 0 < h) :
    E h - E (h+1) = q^h*(1+q^h)*YY h := by
  rw [E_next h hh (hz h hh), E]
  ring

lemma F_rec (a n : ℕ) (ha : 0 < a) :
    cf n (E a) = if a ≤ n then pbar (n-a) - cf (n-a) (E (a+1)) else 0 := by
  rw [E_rec hz a ha, cf, coeff_X_pow_mul']
  simp only [map_sub, P, coeff_mk, cf]

omit hz

/-- Coefficients of the doubled-argument partial theta series times P. -/
def g (a n : ℕ) : ℤ :=
  if 0 < a ∧ 2*a ≤ n then pbar (n-2*a) - g (a+1) (n-2*a) else 0
termination_by n
decreasing_by omega

lemma g_rec (a n : ℕ) (ha : 0 < a) :
    g a n = if 2*a ≤ n then pbar (n-2*a) - g (a+1) (n-2*a) else 0 := by
  rw [g]
  simp only [ha, true_and]

def G (k : ℕ) : Series := mk (g k)

lemma G_rec (k : ℕ) (hk : 0 < k) : G k = q^(2*k)*(P-G (k+1)) := by
  ext n
  rw [G, coeff_mk, g_rec k n hk, coeff_X_pow_mul']
  simp only [map_sub, G, P, coeff_mk]

def R (k : ℕ) : Series := E (2*k-1)+E (2*k)-2*G k

include hz

lemma R_coeff (k n : ℕ) (hk : 0 < k) :
    A pbar k n - B pbar k n = cf n (R k) := by
  rw [bridge pbar (fun a m => cf m (E a)) g (F_rec hz) g_rec k n hk,
    R]
  simp only [cf, two_mul, map_sub, map_add, G, coeff_mk]

lemma R_row (k h : ℕ) (hk : 0 < k) (hh : 0 < h) (e : 2*k = h+1) :
    q * (R k + q^(h+1)*R (k+1)) = (1-q^(h+1))*(E (h+1)-E (h+2)) := by
  have e1 := E_rec hz h hh
  have e2 := E_rec hz (h+1) (by omega)
  have e3 := E_rec hz (h+2) (by omega)
  have eg := G_rec k hk
  unfold R
  rw [show 2*k-1 = h by omega, show 2*(k+1)-1 = h+2 by omega, show 2*(k+1) = h+3 by omega]
  rw [e] at eg ⊢
  simp only [pow_add q h 1, pow_add q h 2, pow_one] at e2 e3 eg ⊢
  linear_combination q * e1 + (q-1) * e2 + e3 - 2*q * eg

lemma R_step (k h : ℕ) (hk : 0 < k) (hh : 0 < h) (e : 2*k = h+1) :
    R k + q^(h+1)*R (k+1) = DD h + q^(h+1)*DD (h+2) := by
  have aux : q * (R k + q^(h+1)*R (k+1)) = q * (DD h + q^(h+1)*DD (h+2)) := by
    rw [R_row hz k h hk hh e, E_diff hz (h+1) (by omega), dStep h hh, pow_succ q h]
    ring
  ext n
  simpa only [q, coeff_succ_X_mul] using congrArg (coeff (R := ℤ) (n+1)) aux

lemma R_eq (k n : ℕ) (hk : 0 < k) : cf n (R k) = cf n (DD (2*k-1)) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    have step := R_step hz k (2*k-1) hk (by omega) (by omega)
    have eq := congrArg (coeff (R := ℤ) n) step
    simp only [map_add, coeff_X_pow_mul', show 2*k-1+2 = 2*(k+1)-1 by omega] at eq
    split at eq
    · have recEq := ih (n-(2*k-1+1)) (by omega) (k+1) (by omega)
      simp only [cf] at recEq ⊢
      rw [recEq] at eq
      exact add_right_cancel eq
    · exact add_right_cancel eq

end
end ACKO
