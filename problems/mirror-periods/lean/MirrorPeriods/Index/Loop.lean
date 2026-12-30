module

public import MirrorPeriods.Index.Determinant
public import Mathlib.Algebra.Field.Rat

/-!
# The rational solution of the loop equations
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- Each transposed equation expresses one charge as 1 minus b times the next. -/
def F : List ℤ → ℚ → ℚ
  | [], q => q
  | b::a, q => 1 - (b:ℚ)*F a q

def loop (n : ℕ) := exponents n ++ [bPrime n, (row n).den, vPrime n]

def root (n : ℕ) : ℚ := (E n:ℚ) / ((multiplier n:ℚ)*mPrime n)

theorem F_append (a b : List ℤ) (q : ℚ) : F (a ++ b) q = F a (F b q) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append, F, ih]

theorem F_value (a : List ℤ) (q : ℚ) :
    F a q = ((-1:ℤ)^a.length:ℤ)*((a.prod:ℚ)*q+B a-a.prod) := by
  induction a with
  | nil => simp [F, B]
  | cons b a ih =>
    have hm : (((-1:ℤ)^a.length : ℤ):ℚ)^2 = 1 := by
      rw [← Int.cast_pow, ← pow_mul, mul_comm, pow_mul]
      simp
    simp only [F, ih, B, List.length_cons, List.prod_cons, Int.cast_mul, Int.cast_sub,
      pow_succ, Int.cast_neg, Int.cast_one]
    linear_combination -hm

theorem loop_value (n : ℕ) (q : ℚ) :
    F (loop n) q - q = (U n:ℚ)*(E n-q*((multiplier n:ℚ)*mPrime n)) := by
  have hp : (exponents n).prod = (data n).P := congrArg State.P (read_exponents n)
  have ht : B (exponents n) = (data n).t := congrArg State.t (read_exponents n)
  have hl : (-1:ℤ)^(exponents n).length = 1 := even_length _ _
  rw [loop, F_append, F_value, hl, hp, ht]
  have hu := congrArg (Int.cast (R := ℚ)) (E_U n)
  have hd := congrArg (Int.cast (R := ℚ)) (determinant n)
  simp only [F, multiplier, Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_add] at hu hd ⊢
  linear_combination -hu - q*hd

theorem denominator_ne {n : ℕ} (hn : 2 ≤ n) :
    (multiplier n:ℚ)*mPrime n ≠ 0 := by
  exact_mod_cast (mul_pos (multiplier_pos n) (defect_bound n hn).1).ne'

theorem loop_iff {n : ℕ} (hn : 2 ≤ n) (q : ℚ) :
    F (loop n) q = q ↔ q = root n := by
  have hu : (U n:ℚ) ≠ 0 := by exact_mod_cast (U_pos n).ne'
  rw [← sub_eq_zero, loop_value, mul_eq_zero, or_iff_right hu, sub_eq_zero,
    root, eq_div_iff (denominator_ne hn), eq_comm]

end MirrorPeriods.Index
