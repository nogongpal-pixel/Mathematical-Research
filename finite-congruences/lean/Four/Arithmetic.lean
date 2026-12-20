import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-! Integer linear certificates. At index i (root 1), children are 2*i and 2*i+1. -/
namespace Four.Arithmetic
inductive Vec where
  | z : Vec
  | t (a : ℤ) (l r : Vec) : Vec

open Vec
def plus : Vec → Vec → Vec
  | z, y => y
  | t a l r, z => t a l r
  | t a l r, t b s u => t (a+b) (plus l s) (plus r u)

def scale (a : ℤ) : Vec → Vec
  | z => z
  | t b s u => t (a*b) (scale a s) (scale a u)

def vanishes : Vec → Bool
  | z => true
  | t a s u => (a == 0 && vanishes s) && vanishes u

inductive Cert where
  | row (a : ℤ) (v : Vec)
  | join (x y : Cert)
open Cert

def total : Cert → Vec
  | row a v => scale a v
  | join x y => plus (total x) (total y)

def check (c : Cert) (a : ℤ) (v : Vec) :=
  vanishes (plus (total c) (scale (-a) v))

variable {K : Type*} [CommRing K] (f : ℕ → K)
def ev : Vec → ℕ → K
  | z, _ => 0
  | t a l r, n => (a : K) * f n + ev l (2*n) + ev r (2*n+1)

def equations : Cert → Prop
  | row _ v => ev f v 1 = 0
  | join x y => equations x ∧ equations y

theorem add_eval (x y : Vec) (i : ℕ) :
    ev f (plus x y) i = ev f x i + ev f y i := by
  induction x generalizing i y with
  | z => simp [plus, ev]
  | t a l r hl hr =>
    cases y with
    | z => simp [plus, ev]
    | t b s u => simp only [plus, ev, hl, hr, Int.cast_add]; ring

theorem scale_eval (a : ℤ) (v : Vec) (i : ℕ) :
    ev f (scale a v) i = (a : K) * ev f v i := by
  induction v generalizing i with
  | z => simp [scale, ev]
  | t b l r hl hr => simp only [scale, ev, hl, hr, Int.cast_mul]; ring

theorem vanishes_eval (v : Vec) (n : ℕ) (h : vanishes v = true) : ev f v n = 0 := by
  induction v generalizing n with
  | z => rfl
  | t a l r hl hr =>
    simp only [vanishes, Bool.and_eq_true, beq_iff_eq] at h
    simp [ev, h.1.1, hl _ h.1.2, hr _ h.2]

theorem total_eval (c : Cert) (h : equations f c) : ev f (total c) 1 = 0 := by
  induction c with
  | row a v => rw [total, scale_eval, show ev f v 1 = 0 from h, mul_zero]
  | join x y hx hy =>
    rw [equations] at h
    rw [total, add_eval, hx h.1, hy h.2, zero_add]

theorem sound (c : Cert) (a : ℤ) (v : Vec) (h : check c a v = true)
    (hu : IsUnit (a : K)) (he : equations f c) : ev f v 1 = 0 := by
  have ht := vanishes_eval f _ 1 (show vanishes (plus (total c) (scale (-a) v)) = true from h)
  rw [add_eval, total_eval f c he, zero_add, scale_eval, Int.cast_neg, neg_mul, neg_eq_zero] at ht
  exact hu.mul_left_cancel (ht.trans (mul_zero _).symm)
end Four.Arithmetic
