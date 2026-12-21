import Four.W4IndependentRows
import Mathlib.Algebra.Field.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination

/-! # A triangular certificate for the projected system

A step forms an integer linear combination of the original equations.
It can mark a coordinate as zero when that combination reduces to a power
of two times the coordinate, after erasing earlier zeros. -/
namespace Four.WeightFour.Projection
namespace Pivot

def put (i : ℕ) (c : ℤ) : Row → Row
  | [] => [(i,c)]
  | (j,d) :: t => if i = j then (i,c+d) :: t else (j,d) :: put i c t

def add (a : ℤ) (dst : Row) : Row → Row
  | [] => dst
  | (i,c) :: t => put i (a*c) (add a dst t)

def combine : Row → Row
  | [] => []
  | (r,a) :: t => add a (combine t) (elementary[r]?.getD [])

def erased (known : List ℕ) (r : Row) :=
  r.all fun (i,c) => c == 0 || known.contains i

abbrev Step := ℕ × ℕ × Row

def check (known : List ℕ) : List Step → Bool
  | [] => true
  | (i,s,r) :: t =>
      erased known (put i (-(2^s)) (combine r)) && check (i :: known) t

def result (known : List ℕ) : List Step → List ℕ
  | [] => known
  | (i,_,_) :: t => result (i :: known) t

variable {K : Type*} [Field K] {x : ℕ → K}

theorem eval_put (i : ℕ) (c : ℤ) (r : Row) :
    evalRow x (put i c r) = (c:K)*x i + evalRow x r := by
  induction r with
  | nil => rfl
  | cons ij t ih =>
    rcases ij with ⟨j,d⟩
    by_cases hij : i = j
    · subst j
      simp only [put, if_true, evalRow, Int.cast_add]
      ring
    · simp only [put, if_neg hij, evalRow, ih]
      ring

theorem eval_add (a : ℤ) (dst r : Row) :
    evalRow x (add a dst r) = (a:K)*evalRow x r + evalRow x dst := by
  induction r with
  | nil => simp only [add, evalRow, mul_zero, zero_add]
  | cons ij t ih =>
    rcases ij with ⟨i,c⟩
    simp only [add, eval_put, ih, Int.cast_mul, evalRow]
    ring

theorem eval_combine (h : Holds x) (r : Row) : evalRow x (combine r) = 0 := by
  induction r with
  | nil => rfl
  | cons ij t ih =>
    rcases ij with ⟨i,c⟩
    simp only [combine, eval_add, eval_of_holds h, ih, mul_zero, add_zero]

def ZeroOn (x : ℕ → K) (known : List ℕ) : Prop := ∀ i ∈ known, x i = 0

theorem eval_erased {known : List ℕ} (hk : ZeroOn x known)
    {r : Row} (hr : erased known r = true) : evalRow x r = 0 := by
  induction r with
  | nil => rfl
  | cons ij t ih =>
    rcases ij with ⟨i,c⟩
    simp only [erased, List.all_cons, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, List.contains_iff] at hr
    rw [evalRow, ih hr.2, add_zero]
    rcases hr.1 with h|h
    · rw [h, Int.cast_zero, zero_mul]
    · rw [hk i h, mul_zero]


theorem check_sound (h2 : (2:K) ≠ 0) (h : Holds x)
    {known : List ℕ} (hk : ZeroOn x known) {s : List Step} (hc : check known s = true) :
    ZeroOn x (result known s) := by
  induction s generalizing known with
  | nil => exact hk
  | cons e t ih =>
    rcases e with ⟨i,k,r⟩
    rw [check, Bool.and_eq_true] at hc
    have hs := eval_erased hk hc.1
    rw [eval_put, eval_combine h, add_zero, Int.cast_neg, Int.cast_pow, Int.cast_ofNat] at hs
    have hv := (mul_eq_zero.mp hs).resolve_left (neg_ne_zero.mpr (pow_ne_zero k h2))
    refine ih (known := i::known) ?_ hc.2
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hv
    · exact hk j hj

def covers (a b : ℕ) (known : List ℕ) :=
  (List.range' a (b+1-a)).all known.contains

theorem cover_sound {a b : ℕ} {known : List ℕ} (hk : ZeroOn x known)
    (hc : covers a b known = true) : ∀ i ∈ Finset.Icc a b, x i = 0 := by
  intro i hi
  rw [Finset.mem_Icc] at hi
  apply hk
  apply List.contains_iff.mp
  apply List.all_eq_true.mp hc i
  rw [List.mem_range'_1]
  omega

end Pivot
end Four.WeightFour.Projection
