import MST87.Septic.Certificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace MST87.Septic.Certificate
open Eqn
theorem check_pass : check.verify 64 160 11000 = true := by
  simpa only [← quick_eq,quick,chk_eval] using checked

theorem reduction {R : Type*} [CommSemiring R] (k x : R) (hR : (4:R) = 0)
    (hF : quartic.run k x = 0) :
    polynomial.run k x = 0 := by
  have h := check.sound 64 160 11000 (by decide) check_pass k x hR
  change polynomial.run k x + quotient.run k x * quartic.run k x = 0 at h
  simpa only [hF,mul_zero,add_zero] using h

variable {R : Type*} [CommRing R]
private lemma rn (n v : ℕ) :
    row (n+1) v = .add (.c (v%4)) (.mul .k (row n (v/4))) := rfl
private lemma rz (v : ℕ) : row 0 v = .c 0 := rfl
private lemma rs (n v : ℕ) (vs : List ℕ) :
    rows n (v :: vs) = .add (row n v) (.mul .x (rows n vs)) := rfl
private lemma re (n : ℕ) : rows n [] = .c 0 := rfl

theorem quartic_value (k x : R) (hR : (4:R) = 0) :
    quartic.run k x = k^4*x - k^4 + 3*k^3*x^2 + 3*k^2*x^3 + 3*k^2*x^2 +
       k*x^4 + 2*k*x^3 + x^4 - x^3 := by
  norm_num [quartic,rs,re,rn,rz,Eqn.run]
  linear_combination (k^4+x^3) * hR

/-- The cleared septuple congruence with its quartic displayed explicitly. -/
theorem finite_identity (k x : R) (hR : (4:R) = 0)
    (hF : k^4*x - k^4 + 3*k^3*x^2 + 3*k^2*x^3 + 3*k^2*x^2 +
       k*x^4 + 2*k*x^3 + x^4 - x^3 = 0) :
    polynomial.run k x = 0 :=
  reduction k x hR ((quartic_value k x hR).trans hF)


end MST87.Septic.Certificate
