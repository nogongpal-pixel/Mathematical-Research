import Jha.CDefs
import Mathlib.Algebra.Field.ZMod

/-! Denominator control and the two product recurrences over dual numbers. -/

namespace Jha.C
open Finset TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime]

lemma scalar_ne {k : ℕ} (hk : 0 < k) (hlt : k < p) : (k : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hk hlt)

private lemma fact_ne {t : ℕ} (h : t < p) : (t.factorial : ZMod p) ≠ 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (scalar_ne (by omega) h) (ih (by omega))

lemma d_nonzero {n : ℕ} (hp : 5 < p) (hn : 2*n+1 < p) : fst (D p n) ≠ 0 := by
  have h : 2*(2*n+1) = 4*n+2 := by omega
  have hu := mul_ne_zero (scalar_ne (p := p) (by decide : 0 < 2) (by omega))
    (scalar_ne (by omega) hn)
  rw [← Nat.cast_mul, h] at hu
  push_cast at hu
  simpa [D] using pow_ne_zero 5 hu

private lemma rise_unit {k r : ℕ} (hk : 1 ≤ k) (hr : k+r ≤ p) :
    fst (rise (pt p k) r) ≠ 0 := by
  change fstHom (ZMod p) (ZMod p) (ZMod p) _ ≠ 0
  rw [rise, map_prod, prod_ne_zero_iff]
  intro i hi
  have h := mem_range.mp hi
  simpa [pt] using scalar_ne (p := p) (k := k+i) (by omega) (by omega)

private lemma step_coeff {n : ℕ} (hn : 2*(n+1)<p) :
    coeff p (n+1) * D p n = coeff p n * (-((n : A p)+1)^5) := by
  have he (j : ℕ) (hj : 2*j<p) :
      coeff p j * ((2*j).factorial : A p)^5 = (-1:A p)^j * (j.factorial : A p)^10 := by
    rw [coeff, mul_assoc, TrivSqZeroExt.inv_mul_cancel (x := ((2*j).factorial : A p)^5)
      (by rw [fst_pow, fst_natCast]; exact pow_ne_zero _ (fact_ne hj)), mul_one]
  have hf : (((2*(n+1)).factorial : A p)^5) =
      D p n * ((n:A p)+1)^5 * ((2*n).factorial : A p)^5 := by
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    unfold D
    ring
  have hl := he (n+1) hn
  rw [hf, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_succ, pow_succ (-1 : A p)] at hl
  have hr := he n (by omega)
  have hu : IsUnit ((((n:A p)+1)^5) * ((2*n).factorial : A p)^5) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, fst_mul, fst_pow, fst_pow, fst_natCast]
    exact mul_ne_zero (pow_ne_zero _ (by simpa using scalar_ne (k := n+1) (p := p) (by omega) (by omega))) (pow_ne_zero _ (fact_ne (by omega)))
  apply hu.mul_right_cancel
  linear_combination hl + ((n:A p)+1)^10 * hr

lemma rise_last (w : A p) (r : ℕ) : rise w (r+1) = rise w r * (w + (r : A p)) :=
  prod_range_succ _ _

lemma rise_first (w : A p) (r : ℕ) : rise w (r+1) = w * rise (w+1) r := by
  rw [rise, prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  simp only [rise, Nat.cast_succ, add_assoc, add_comm (1 : A p)]

private lemma rise_shift (w : A p) (r : ℕ) :
    rise (w+1) r * w = rise w r * (w + (r : A p)) := by
  rw [mul_comm, ← rise_first, rise_last]

private lemma rise_grow (w : A p) (n : ℕ) :
    rise (w - 2*((n+1:ℕ):A p)) (5*(n+1)+1) =
    rise (w - 2*(n:A p)) (5*n+1) * ((w-2*(n:A p)-1)*(w-2*(n:A p)-2)*
      (w+3*(n:A p)+1)*(w+3*(n:A p)+2)*(w+3*(n:A p)+3)) := by
  rw [show 5*(n+1)+1 = 5*n+1+1+1+1+1+1 by omega, rise_first, rise_first,
    rise_last, rise_last, rise_last]
  push_cast
  rw [show w-2*((n:A p)+1)+1+1 = w-2*(n:A p) by ring]
  ring

lemma eval_U {k n : ℕ} (hk : 1 ≤ k) (h : k+n < p) :
    U n (pt p k) * rise (pt p k) (n+1)^5 =
    coeff p n * rise (pt p k-2*(n:A p)) (5*n+1) := by
  rw [U, mul_assoc, TrivSqZeroExt.inv_mul_cancel (x := rise (pt p k) (n+1)^5)
    (by rw [fst_pow]; exact pow_ne_zero _ (rise_unit hk (by omega))), mul_one]

lemma pt_succ (p k : ℕ) : pt p (k+1) = pt p k + 1 := by
  simp only [pt, Nat.cast_succ]
  ring

private lemma clear_rise {n k : ℕ} (hk : 1 ≤ k) (h : k+n<p) :
    IsUnit (rise (pt p k) (n+1)^5) := by
  rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, fst_pow]
  exact pow_ne_zero _ (rise_unit hk (by omega))

private lemma step_alg {a b c d x y v u s r : A p}
    (ha : IsUnit a) (hv : v * (a*b) = y * (s*r))
    (hu : u * a = x * s) (hh : y*d = x*c) : v*(d*b) = u*(c*r) := by
  apply ha.mul_right_cancel
  linear_combination d * hv - c*r * hu + s*r*hh

lemma step_n {n k : ℕ} (hk : 1 ≤ k) (h : k+n+1 < p) (hn : 2*(n+1) < p) :
    let w := pt p k
    let t := (n:A p)
    U (n+1) w * (D p n * (w+t+1)^5) = U n w *
      (-(t+1)^5 * ((w-2*t-1)*(w-2*t-2)*(w+3*t+1)*(w+3*t+2)*(w+3*t+3))) := by
  dsimp only
  have hv := eval_U (p:=p) (n:=n+1) hk (by omega)
  rw [rise_grow, rise_last, Nat.cast_succ, ← add_assoc, mul_pow] at hv
  exact step_alg (clear_rise hk (by omega)) hv (eval_U hk (by omega)) (step_coeff hn)

private lemma col_alg {a b c d x y z v u s r t : A p}
    (ha : IsUnit a) (hv : v*d = x*t) (hu : u*a = x*s)
    (hh : d*c = a*b) (hr : t*y = s*z) (hy : c = r) :
    v*y*b = u*z*r := by
  subst r
  apply ha.mul_right_cancel
  linear_combination y*c*hv - z*c*hu - v*y*hh + x*c*hr

lemma step_w {n k : ℕ} (hk : 1 ≤ k) (h : k+n+1 < p) :
    let w := pt p k
    let t := (n:A p)
    U n (w+1) * (w-2*t) * (w+t+1)^5 = U n w * (w+3*t+1) * w^5 := by
  dsimp only
  have hv := eval_U (n:=n) (k:=k+1) (p:=p) (by omega) (by omega)
  rw [pt_succ, show pt p k + 1 - 2*(n:A p) = pt p k - 2*(n:A p) + 1 by ring] at hv
  have hh := congrArg (fun x : A p => x^5) (rise_shift (pt p k) (n+1))
  dsimp only at hh
  rw [mul_pow, mul_pow, Nat.cast_succ, ← add_assoc] at hh
  have hr := rise_shift (pt p k - 2*(n:A p)) (5*n+1)
  rw [show pt p k - 2*(n:A p) + ((5*n+1:ℕ):A p) = pt p k + 3*(n:A p) + 1 by
    push_cast; ring] at hr
  exact col_alg (clear_rise hk (by omega)) hv (eval_U hk (by omega)) hh hr rfl
end Jha.C
