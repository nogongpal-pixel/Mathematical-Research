module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Algebra.Rat

/-!
# Real formal series, geometric factors and logarithmic differentiation
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

abbrev PS := PowerSeries ℝ

def θ (f : PS) := derivative f * X
def line (x : ℝ) : PS := 1 - C x * X
def geo (x : ℝ) : PS := mk fun k => x^k
def link (a b : ℝ) : PS := line a * geo b
def exponential (h : PS) := subst h (exp ℝ)

variable (f g h : PS) (x a b : ℝ)

theorem coeff_θ (n : ℕ) : coeff n (θ f) = coeff n f * n := by
  cases n
  · simp [θ, coeff_zero_eq_constantCoeff_apply]
  rw [θ, ← pow_one (X : PS), coeff_mul_X_pow, coeff_derivative, Nat.cast_succ]
theorem θ_mul : θ (f*g) = θ f*g + f*θ g := by
  rw [θ, θ, θ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul,
    add_comm, mul_comm g, mul_assoc f, mul_right_comm (derivative f)]
theorem θ_sub : θ (f-g) = θ f - θ g := by simp [θ, sub_mul]
theorem θ_C : θ (C x) = 0 := by simp [θ]
theorem θ_X : θ X = X := by simp [θ]
theorem θ_one : θ 1 = 0 := by simp [θ]
theorem θ_exp (hh : constantCoeff h = 0) : θ (exponential h) = exponential h * θ h := by
  rw [exponential, θ, θ, derivative_subst (HasSubst.of_constantCoeff_zero' hh),
    derivative_exp, mul_assoc]
theorem const_exp (hh : constantCoeff h = 0) : constantCoeff (exponential h) = 1 := by
  simpa using! constantCoeff_subst_of_constantCoeff_zero (a := h) hh (exp ℝ)

@[simp] theorem coeff_geo (k : ℕ) : coeff k (geo x) = x^k := coeff_mk _ _
@[simp] theorem const_geo : constantCoeff (geo x) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]
@[simp] theorem const_line : constantCoeff (line x) = 1 := by simp [line]
@[simp] theorem const_link : constantCoeff (link a b) = 1 := by simp [link]

theorem coeff_line (k : ℕ) : coeff (k+1) (line x * f) = coeff (k+1) f - x * coeff k f := by
  rw [line, sub_mul, one_mul, mul_right_comm (C x), map_sub, ← pow_one (X : PS),
    coeff_mul_X_pow, coeff_C_mul]

@[simp] theorem line_geo : line x * geo x = 1 := by
  refine PowerSeries.ext fun n => ?_
  cases n
  all_goals simp [coeff_zero_eq_constantCoeff_apply, coeff_line, pow_succ', coeff_one]

theorem θ_line : θ (line x) = (1 - geo x) * line x := by
  rw [sub_mul, one_mul, mul_comm (geo x), line_geo, line, θ_sub, θ_one,
    θ_mul, θ_C, θ_X, zero_mul, zero_add, sub_right_comm 1, sub_self]
theorem θ_geo : θ (geo x) = (geo x - 1) * geo x := by
  have he := congrArg θ (line_geo x)
  rw [θ_mul, θ_line, mul_assoc, line_geo, mul_one, θ_one] at he
  have hh : line x * θ (geo x) = geo x - 1 := by simpa using eq_neg_of_add_eq_zero_right he
  rw [← hh, mul_right_comm, line_geo, one_mul]

theorem θ_link : θ (link a b) = (geo b - geo a) * link a b := by
  rw [link, θ_mul, θ_line, θ_geo]
  ring

end MirrorPeriods.Moments
