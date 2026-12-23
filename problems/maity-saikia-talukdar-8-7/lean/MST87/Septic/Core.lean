import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
Bivariate Kronecker certificates for polynomials with natural coefficients.
A bound on evaluation at 1 bounds every coefficient. Digit recovery is
proved over ℕ, using no auxiliary oracle or runtime-dependent axiom.
-/
open Polynomial
namespace MST87.Septic

theorem mass (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 :=
  Polynomial.induction_on' p
    (fun f g hf hg => by simpa only [coeff_add, eval_add] using Nat.add_le_add hf hg)
    (fun j a => by by_cases h : j = i <;> simp [coeff_monomial,h])

theorem split (p : ℕ[X]) (b : ℕ) :
    p.eval b = b * p.divX.eval b + p.coeff 0 :=
  by simpa only [eval_add, eval_mul, eval_X, eval_C, mul_comm]
      using congrArg (eval b) (divX_mul_X_add p).symm

theorem digit {b : ℕ} (hb : 0 < b) (p : ℕ[X]) (i : ℕ)
    (h : ∀ j, p.coeff j < b) :
    p.coeff i = p.eval b / b^i % b := by
  induction i generalizing p with
  | zero => simp only [pow_zero,Nat.div_one,split p b,Nat.mul_add_mod,
      Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    have hq : p.eval b / b = p.divX.eval b := by
      simp only [split p b,Nat.mul_add_div hb, Nat.div_eq_of_lt (h 0), add_zero]
    simpa only [coeff_divX, ← hq, Nat.div_div_eq_div_mul, ← pow_succ'] using
      ih p.divX (fun j => by simpa only [coeff_divX] using h (j+1))

def msk (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * msk b n + 3

theorem msk_value (b n : ℕ) :
    b * msk b n + 3 = msk b n + 3 * b^n := by
  induction n with
  | zero => simp [msk]
  | succ n ih =>
    simpa only [msk,pow_succ',mul_add,← mul_assoc, mul_comm 3 b, Nat.add_assoc, add_comm 3]
      using congrArg (fun x => b*x+3) ih

theorem msk_digit (b n i : ℕ) (h : 3 < b) (hi : i < n) :
    msk b n / b^i % b = 3 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp only [pow_zero, Nat.div_one, msk, Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      simpa only [msk, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (show b>0 by omega),
        Nat.div_eq_of_lt h, add_zero] using ih n (by omega)

theorem msk_formula (b n : ℕ) (h : 3 < b) :
    msk b n = (3*b^n - 3)/(b-1) := by
  have g := msk_value b n
  have f : (b-1)*msk b n = 3*b^n-3 := by
    rw [Nat.sub_mul,one_mul]
    omega
  rw [←f,Nat.mul_div_cancel_left _ (by omega)]

theorem read_mod_four (M a : ℕ) (h : a &&& M = 0) (hm : M % 4 = 3) :
    a % 4 = 0 := by
  have aux (x : ℕ) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
  calc
    a % 4 = a &&& 3 := (aux _).symm
    _ = a &&& (M &&& 3) := by rw [aux M,hm]
    _ = 0 := by rw [←Nat.and_assoc,h] ; rfl

theorem read_mask (w d a n : ℕ) (hw : 2 ≤ w)
    (hl : a < (2^w)^d) (h : a &&& msk (2^w) d = 0) :
    a / (2^w)^n % 4 = 0 := by
  by_cases hd : n < d
  · have hb : 3 < 2^w := Nat.pow_le_pow_right (show 2 > 0 by decide) hw
    have e := congrArg (fun v => v >>> (w*n)) h
    have r : (a/(2^w)^n) &&& (msk (2^w) d / (2^w)^n) = 0 := by
      have e2 := Nat.shiftRight_and_distrib.symm.trans e
      simpa only [Nat.shiftRight_eq_div_pow, pow_mul,
        Nat.zero_div] using e2
    exact read_mod_four _ _ r (by
      have h4 : 4 ∣ 2^w := pow_dvd_pow (2:ℕ) hw
      rw [←Nat.mod_mod_of_dvd _ h4, msk_digit _ _ _ hb hd])
  · exact (congrArg (· % 4) (Nat.div_eq_of_lt
      (hl.trans_le (Nat.pow_le_pow_right (by exact Nat.two_pow_pos _) (by omega)))))

inductive Eqn where
  | c : ℕ → Eqn
  | k | x
  | add : Eqn → Eqn → Eqn
  | mul : Eqn → Eqn → Eqn
  | pow : Eqn → ℕ → Eqn

namespace Eqn
variable {R : Type*} [CommSemiring R]

def run (k x : R) : Eqn → R
  | .c n => n
  | .k => k
  | .x => x
  | .add f g => f.run k x + g.run k x
  | .mul f g => f.run k x * g.run k x
  | .pow f n => f.run k x ^ n

theorem run_map {S : Type*} [CommSemiring S] (p : Eqn) (f : R →+* S) (k x : R) :
    f (p.run k x) = p.run (f k) (f x) := by
  induction p <;> simp [run, *]

abbrev Bi := Polynomial (Polynomial ℕ)

noncomputable def poly (p : Eqn) : Bi := p.run (C X) X

theorem poly_eval (p : Eqn) (k x : R) :
    p.poly.eval₂ (eval₂RingHom (Nat.castRingHom R) k) x = p.run k x := by
  have h := run_map p (eval₂RingHom (eval₂RingHom (Nat.castRingHom R) k) x)
    (C X : Bi) X
  simpa only [poly, show ∀ f : Bi, (eval₂RingHom (eval₂RingHom (Nat.castRingHom R) k) x) f =
    eval₂ (eval₂RingHom (Nat.castRingHom R) k) x f from fun _ => rfl,
    eval₂_X,eval₂_C,show (eval₂RingHom (Nat.castRingHom R) k) X = k from eval₂_X ..]
    using h


end Eqn
end MST87.Septic
