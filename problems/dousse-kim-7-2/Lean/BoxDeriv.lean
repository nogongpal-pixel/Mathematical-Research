import QProof.Gauss
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic

/-!
Finite logarithmic derivative for the Dousse--Kim rectangle.
Every identity is polynomial in the evaluation parameter. The proof uses
the rectangle recurrence and finite convolutions only, with no division.
-/

namespace DK72
open Polynomial Finset
noncomputable section

def boxEval (m n : ℕ) (z : ℂ) : ℂ := (box m n).eval₂ (Nat.castRingHom ℂ) z

def logWeight (n r : ℕ) (z : ℂ) : ℂ :=
  1 + if Even r then 2 * ∑ j ∈ range n, z^((r+1)*(j+1)) else 0

private def logConv (b w : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ r ∈ range (m+1), b (m-r) * w r

private def jump (u : ℂ) (r : ℕ) : ℂ :=
  if Even r then 2*u^(r+1) else 0

@[simp] theorem boxEval_zero (n : ℕ) (z : ℂ) : boxEval 0 n z = 1 := by simp [boxEval]

theorem boxEval_step (m n : ℕ) (z : ℂ) :
    boxEval (m+1) (n+1) z =
      boxEval (m+1) n z + z^(n+1)*(boxEval m (n+1) z + boxEval m n z) := by
  simp only [boxEval, box_step, eval₂_add, eval₂_mul, eval₂_X_pow]

private theorem jump_two (u : ℂ) (r : ℕ) : jump u (r+2) = u^2 * jump u r := by
  have e : Even (r+2) ↔ Even r := by simp [Nat.even_iff]
  simp only [jump, e, show r+2+1=2+(r+1) by omega, pow_add u 2]
  split <;> ring

private theorem jump_conv (b : ℕ → ℂ) (u : ℂ) (m : ℕ) :
    logConv b (jump u) (m+2) = 2*u*b (m+2) + u^2 * logConv b (jump u) m := by
  rw [logConv, sum_range_succ', sum_range_succ', logConv]
  simp only [Nat.add_sub_add_right, Nat.sub_zero, show jump u 1 = 0 by simp [jump],
    show jump u 0 = 2*u by simp [jump], mul_zero, add_zero, jump_two]
  rw [Finset.mul_sum, add_comm (2*u*_), mul_comm (2*u)]
  simp only [mul_left_comm _ (u^2)]

private theorem logWeight_step (n r : ℕ) (z : ℂ) :
    logWeight (n+1) r z = logWeight n r z + jump (z^(n+1)) r := by
  simp only [logWeight, jump, sum_range_succ, ← pow_mul, Nat.mul_comm (n+1)]
  split <;> ring

private theorem logConv_step (a b w : ℕ → ℂ) (u : ℂ)
    (h0 : b 0 = a 0) (hab : ∀ i, b (i+1) = a (i+1) + u*(b i+a i)) (m : ℕ) :
    logConv b w (m+1) = logConv a w (m+1) + u * (logConv b w m + logConv a w m) := by
  simp only [logConv, sum_range_succ _ (m+1), Nat.sub_self, h0]
  rw [add_right_comm _ (a 0 * _), ← sum_add_distrib, Finset.mul_sum, ← sum_add_distrib]
  refine congrArg (· + a 0 * w (m+1)) (sum_congr rfl fun r hr => ?_)
  rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hr)), hab]
  ring

private theorem jump_recur (a b : ℕ → ℂ) (u : ℂ)
    (h0 : b 0 = a 0) (hab : ∀ i, b (i+1) = a (i+1) + u*(b i+a i)) (m : ℕ) :
    logConv b (jump u) (m+1) =
      u * (a (m+1) + b (m+1)) + u * logConv b (jump u) m := by
  induction m with
  | zero =>
    simp [logConv, sum_range_succ, jump, h0, hab 0]
    ring
  | succ m ih =>
    rw [jump_conv, ih, hab (m+1)]
    ring

private theorem deriv_step (a b w : ℕ → ℂ) (u : ℂ)
    (h0 : b 0 = a 0) (hab : ∀ i, b (i+1) = a (i+1) + u*(b i+a i))
    (ha : ∀ m : ℕ, (m+1 : ℂ)*a (m+1) = logConv a w m) (m : ℕ) :
    (m+1 : ℂ)*b (m+1) = logConv b w m + logConv b (jump u) m := by
  induction m with
  | zero =>
    rw [hab 0, h0]
    have e : a 1 = a 0 * w 0 := by simpa [logConv] using ha 0
    simp [logConv, jump, e, h0]
    ring
  | succ m ih =>
    rw [logConv_step a b w u h0 hab, jump_recur a b u h0 hab, ← ha, ← ha,
      ← sub_eq_iff_eq_add.mpr ih, hab (m+1), Nat.cast_succ]
    ring

/-- The logarithmic derivative recurrence for every complex argument. -/
theorem box_log_deriv (m n : ℕ) (z : ℂ) :
    (m+1 : ℂ) * boxEval (m+1) n z =
      ∑ r ∈ range (m+1), boxEval (m-r) n z * logWeight n r z := by
  induction n generalizing m with
  | zero => simp [boxEval, logWeight]
  | succ n ih =>
    have harr := fun i => boxEval_step i n z
    have hh := deriv_step (fun i => boxEval i n z) (fun i => boxEval i (n+1) z)
      (fun r => logWeight n r z) (z^(n+1)) (by simp) harr ih m
    simpa only [logWeight_step n, mul_add, sum_add_distrib, logConv] using hh

end
end DK72
