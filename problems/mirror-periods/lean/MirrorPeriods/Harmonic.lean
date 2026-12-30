module

public import MirrorPeriods.Projection
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Tactic.FieldSimp

/-!
# The two harmonic identities, including the negative branch

The two base series G satisfy G' (1 - s t) = G, with s = 1 and s = -1.
The ordinary logarithmic insertion L has L' (1 - s t) = 1. These give a
pair of triangular recurrences, also at and beyond the zero of a binomial.
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Harmonic
open PowerSeries MirrorPeriods.Lattice

abbrev PS := PowerSeries ℚ

def geom : PS := mk fun _ => 1
def linear : PS := 1 + X
def weight (s : ℤ) : PS := 1 - X * C (s:ℚ)

def comb (a b : ℕ) : ℚ :=
  ((a+b).factorial : ℚ) / ((a.factorial : ℚ) * b.factorial)

def tail (a k : ℕ) : ℚ :=
  (-1:ℚ)^k * a.factorial * k.factorial / (a+k+1).factorial

structure Pair (s : ℤ) (G : PS) : Prop where
  start : constantCoeff G = 1
  base : derivative G * weight s = G
  ins : derivative (signedLog s) * weight s = 1

variable {s : ℤ} {G : PS}

theorem recurrence {F R : PS} {a : ℕ}
    (h : derivative F * weight s = C (a:ℚ) * F + R) (n : ℕ) :
    coeff (n+1) F * ((n:ℚ)+1) = (a + (s:ℚ)*n) * coeff n F + coeff n R := by
  have e := congrArg (coeff n) h
  rw [weight, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_derivative, coeff_mul_C,
    Euler.coeff_theta, map_add, coeff_C_mul] at e
  linear_combination e

theorem Pair.base_pow (h : Pair s G) (a : ℕ) :
    derivative (G^a) * weight s = C (a:ℚ) * G^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul, mul_assoc,
      h.base, mul_assoc G, ih, Nat.cast_succ, map_add, map_one]
    ring

theorem Pair.step (h : Pair s G) (a n : ℕ) :
    coeff (n+1) (G^a) * ((n:ℚ)+1) = (a + (s:ℚ)*n) * coeff n (G^a) ∧
    coeff (n+1) (G^a * signedLog s) * ((n:ℚ)+1) =
      (a + (s:ℚ)*n) * coeff n (G^a * signedLog s) + coeff n (G^a) := by
  refine ⟨by simpa using recurrence ((h.base_pow a).trans (add_zero _).symm) n,
    recurrence (a:=a) ?_ n⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul, mul_assoc, h.ins, mul_one,
    mul_assoc (signedLog s), h.base_pow]
  ac_rfl

theorem geom_inv : geom * (1-X) = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [mul_sub, mul_one, map_sub, ← pow_one (X : PS), coeff_mul_X_pow']
  cases n
  all_goals simp [geom, coeff_one]

theorem log_deriv : derivative (signedLog 1) = geom := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_derivative, signedLog, geom]
  exact inv_mul_cancel₀ (by positivity)

theorem geom_pair : Pair 1 geom := by
  refine ⟨rfl, ?_, by simpa [weight, log_deriv] using geom_inv⟩
  have e := congrArg derivative (show geom * (1-X) = 1 from geom_inv)
  simp [Derivation.leibniz, smul_eq_mul] at e
  simpa [weight, mul_comm] using (neg_add_eq_zero.mp e).symm

theorem log_eq : signedLog (-1) = PowerSeries.log ℚ := by
  refine PowerSeries.ext fun n => ?_
  cases n
  all_goals simp [signedLog]

theorem linear_pair : Pair (-1) linear := by
  constructor
  all_goals simp [linear, weight, log_eq, derivative_log_mul_one_add_X]

theorem Pair.start_coeff (h : Pair s G) (a : ℕ) :
    coeff 0 (G ^ a) = 1 ∧ coeff 0 (G ^ a * signedLog s) = 0 := by
  simp [coeff_zero_eq_constantCoeff_apply, h.start, signedLog]

@[simp] theorem comb_zero (a : ℕ) : comb a 0 = 1 := by
  simp [comb, Nat.factorial_ne_zero]

theorem comb_step (a b : ℕ) :
    comb a (b+1) * ((b:ℚ)+1) = (a + (1:ℚ) + b) * comb a b := by
  rw [comb, comb, ← Nat.add_assoc, Nat.factorial_succ (a+b), Nat.factorial_succ b]
  push_cast
  field_simp
  ring

theorem rising (a b : ℕ) :
    coeff b (geom^(a+1)) = comb a b ∧
    coeff b (geom^(a+1) * signedLog 1) = comb a b * (harmonic (a+b) - harmonic a) := by
  induction b with
  | zero => simpa using geom_pair.start_coeff (a+1)
  | succ b ih =>
    have st := geom_pair.step (a+1) b
    simp only [ih.1, ih.2, Nat.cast_succ, Int.cast_one, one_mul] at st
    refine ⟨mul_right_cancel₀ (by positivity) (st.1.trans (comb_step a b).symm),
      mul_right_cancel₀ (by positivity : (b:ℚ)+1 ≠ 0) ?_⟩
    rw [st.2, mul_right_comm (comb a (b+1)), comb_step, ← Nat.add_assoc,
      harmonic_succ, Nat.cast_succ, Nat.cast_add]
    field_simp
    ring

theorem comb_shift (m b : ℕ) :
    comb m (b+1) * ((b:ℚ)+1) = (m+1:ℚ) * comb (m+1) b := by
  rw [comb, comb, show m+1+b=m+(b+1) by omega, Nat.factorial_succ m, Nat.factorial_succ b]
  push_cast
  field_simp

theorem falling_aux (m b : ℕ) :
    coeff b (linear^(m+b)) = comb m b ∧
    coeff b (linear^(m+b) * signedLog (-1)) =
      comb m b * (harmonic (m+b) - harmonic m) := by
  induction b generalizing m with
  | zero => simpa using linear_pair.start_coeff m
  | succ b ih =>
    have st := linear_pair.step (m+1+b) b
    have e : ((m+1+b:ℕ):ℚ) + ((-1:ℤ):ℚ) * b = (m:ℚ)+1 := by simp
    rw [e, (ih (m+1)).1, (ih (m+1)).2, show m+1+b = m+(b+1) by omega] at st
    refine ⟨mul_right_cancel₀ (by positivity) (st.1.trans (comb_shift m b).symm),
      mul_right_cancel₀ (by positivity : (b:ℚ)+1 ≠ 0) ?_⟩
    rw [st.2, mul_right_comm (comb m (b+1)), comb_shift, harmonic_succ m, Nat.cast_succ]
    field_simp
    ring

theorem falling (a b : ℕ) (hb : b ≤ a) :
    coeff b (linear^a) = comb (a-b) b ∧
    coeff b (linear^a * signedLog (-1)) =
      comb (a-b) b * (harmonic a - harmonic (a-b)) := by
  simpa only [Nat.sub_add_cancel hb] using falling_aux (a-b) b

@[simp] theorem zero_comb (b : ℕ) : comb 0 b = 1 := by simp [comb, Nat.factorial_ne_zero]

theorem tail_start (a : ℕ) : tail a 0 * (a+1:ℚ) = 1 := by
  simp [tail, Nat.factorial_succ]
  field_simp

theorem tail_step (a k : ℕ) : tail a (k+1) * (((a+k+1:ℕ):ℚ) + 1) = -(k+1:ℚ) * tail a k := by
  rw [tail, tail, Nat.factorial_succ (a+(k+1)), Nat.factorial_succ k, pow_succ, ← Nat.add_assoc]
  push_cast
  field_simp

/-- The simple zero at b = a + 1 starts an alternating, nonzero tail. -/
theorem past (a k : ℕ) :
    coeff (a+k+1) (linear^a) = 0 ∧
    coeff (a+k+1) (linear^a * signedLog (-1)) = tail a k := by
  induction k with
  | zero =>
    have st := linear_pair.step a a
    simp [(falling a a le_rfl).1] at st
    exact ⟨st.1.resolve_right (by positivity),
      mul_right_cancel₀ (by positivity) (st.2.trans (tail_start a).symm)⟩
  | succ k ih =>
    have st := linear_pair.step a (a+k+1)
    have e : (a:ℚ) + ((-1:ℤ):ℚ) * ((a+k+1:ℕ):ℚ) = -(k+1:ℚ) := by
      push_cast
      ring
    rw [ih.1, ih.2, e, mul_zero, add_zero] at st
    exact ⟨(mul_eq_zero.mp st.1).resolve_right (by positivity),
      mul_right_cancel₀ (by positivity) (st.2.trans (tail_step a k).symm)⟩

end MirrorPeriods.Harmonic

namespace MirrorPeriods

inductive Chart
  | naive
  | trueMap
  deriving DecidableEq

namespace Chart
open PowerSeries MirrorPeriods.Lattice Harmonic

def sign : Chart → ℤ
  | naive => 1
  | trueMap => -1

def base : Chart → PS
  | naive => geom
  | trueMap => linear

def initial : Chart → PS
  | naive => geom
  | trueMap => 1

/-- Given the distinguished exponent a in the chosen chart and the sum b
of the remaining exponents, this is the unprojected period coefficient
before expanding the b-th power of the sum of the other variables. -/
def ordinary (c : Chart) (a b : ℕ) : ℚ :=
  match c with
  | naive => comb a b
  | trueMap => if b ≤ a then comb (a-b) b else 0

def inserted (c : Chart) (a b : ℕ) : ℚ :=
  match c with
  | naive => comb a b * (harmonic (a+b) - harmonic a)
  | trueMap => if b ≤ a then comb (a-b) b * (harmonic a - harmonic (a-b))
      else tail a (b-a-1)

theorem coefficients (c : Chart) (a b : ℕ) :
    coeff b (c.base^a * c.initial) = c.ordinary a b ∧
    coeff b (c.base^a * (c.initial * signedLog c.sign)) = c.inserted a b := by
  cases c with
  | naive => simpa only [base, initial, ordinary, inserted, sign, pow_succ, mul_assoc] using rising a b
  | trueMap =>
    by_cases h : b ≤ a
    · simpa [base, initial, ordinary, inserted, sign, h] using falling a b h
    · simpa only [base, initial, ordinary, inserted, sign, h, ite_false, mul_one, one_mul,
        show a + (b-a-1) + 1 = b by omega] using past a (b-a-1)

end Chart
end MirrorPeriods
