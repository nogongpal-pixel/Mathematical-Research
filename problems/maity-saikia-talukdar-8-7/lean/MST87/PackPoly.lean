import MST87.PackBase
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace MST87.Packed
noncomputable section
open Polynomial

private lemma digit_congr (v : ℤ) (hv : 0 < v) (a b : ℤ) (n : ℕ)
    (h : a ≡ b [ZMOD v^(n+1)]) : a / v^n ≡ b / v^n [ZMOD v] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h
  exact Int.modEq_iff_add_fac.mpr ⟨t, by
    rw [ht, pow_succ, mul_assoc, mul_comm (v^n), Int.add_mul_ediv_right _ _ (pow_ne_zero n hv.ne')]⟩

private lemma split_eval (v : ℤ) (p : ℤ[X]) :
    p.eval v = p.coeff 0 + p.divX.eval v * v := by
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using
    congrArg (eval v) (divX_mul_X_add p).symm

private lemma digit_step (v : ℤ) (hv : 0 < v) (p : ℤ[X])
    (h : 0 ≤ p.coeff 0 ∧ p.coeff 0 < v) : p.eval v / v = p.divX.eval v := by
  rw [split_eval, Int.add_mul_ediv_right _ _ hv.ne', Int.ediv_eq_zero_of_lt h.1 h.2, zero_add]

private lemma digit_at (v : ℤ) (hv : 0 < v) (p : ℤ[X]) (n : ℕ)
    (h : ∀ i < n, 0 ≤ p.coeff i ∧ p.coeff i < v) :
    p.coeff n ≡ p.eval v / v^n [ZMOD v] := by
  induction n generalizing p with
  | zero => exact Int.modEq_iff_add_fac.mpr ⟨p.divX.eval v, by
      rw [pow_zero, Int.ediv_one, split_eval, mul_comm]⟩
  | succ n ih =>
    simpa only [coeff_divX, ← digit_step v hv p (h 0 (Nat.succ_pos _)), Int.ediv_ediv hv.le,
        ← pow_succ'] using ih p.divX
      (fun i hi => by simpa only [coeff_divX] using h (i+1) (Nat.succ_lt_succ hi))

theorem digit_recover (v : ℤ) (hv : 0 < v) (p : ℤ[X]) (n m : ℕ) (hn : n < m)
    (h : ∀ i < n, 0 ≤ p.coeff i ∧ p.coeff i < v) (x : ℤ)
    (rep : p.eval v ≡ x [ZMOD v^m]) :
    p.coeff n ≡ x / v^n [ZMOD v] :=
  (digit_at v hv p n h).trans (digit_congr v hv _ _ n (rep.of_dvd (pow_dvd_pow v hn)))

def pprod (N d : ℕ) : ℤ[X] := ∏ i ∈ Finset.range N, (1 + 3 * X^(d*(i+1)))

theorem pprod_cast (N d : ℕ) : (pprod N d : PS) = PF N d := by
  induction N with
  | zero => simp [pprod, PF]
  | succ n ih =>
    simpa only [pprod, PF, Finset.prod_range_succ, coe_pow, coe_mul, coe_add, coe_X, coe_one, show ((3:ℤ[X]):PS) = 3 from by
      rw [show (3:ℤ[X]) = 1+1+1 by norm_num, coe_add, coe_add, coe_one, show (1:PS)+1+1 = 3 by norm_num]] using
       congrArg (· * (1+3*PowerSeries.X^(d*(n+1)))) ih
end
end MST87.Packed
