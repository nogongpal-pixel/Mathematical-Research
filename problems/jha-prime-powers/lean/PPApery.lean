import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Apéry's finite inverse-binomial identity (Sun, arXiv:1111.4988,
Lemma 2.3, equation (2.6)). The recurrence below is a rational telescoping
proof, valid for every length, including the empty sum. -/
namespace Four.Apery
open Finset

def kernel (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => -kernel n k*((k:ℚ)+1)^2 /
      (((n:ℚ)-k)*((n:ℚ)+k+1))

private theorem shift (n k : ℕ) (hk : k ≤ n) :
    kernel (n+1) k = kernel n k * ((n:ℚ)+1-k) / ((n:ℚ)+1+k) := by
  induction k with
  | zero => simp [kernel,show (n:ℚ)+1≠0 by positivity]
  | succ k ih =>
    rw [kernel, kernel, ih (by omega)]
    push_cast
    have hk' : (k:ℚ) < n := by exact_mod_cast (show k < n by omega)
    field_simp [show (n:ℚ)-k ≠ 0 by linarith, show (n:ℚ)+1-k≠0 by linarith]
    ring

private def cert (n k : ℕ) : ℚ :=
  -2*kernel n k/(((n:ℚ)+k+1)*((n:ℚ)+1)^2)

private theorem step (n k : ℕ) (hk : k < n) :
    (kernel (n+1) (k+1)-kernel n (k+1))/((k:ℚ)+1)^3 = cert n (k+1)-cert n k := by
  rw [shift _ _ (by omega)]
  unfold cert
  rw [kernel]
  push_cast
  have hkn : (k:ℚ) < n := by exact_mod_cast hk
  field_simp [show (n:ℚ)-k≠0 by linarith]
  ring

private theorem diag (n : ℕ) :
    kernel (n+1) (n+1) = -kernel n n*((n:ℚ)+1)/(2*(2*n+1)) := by
  rw [kernel, shift _ _ le_rfl]
  push_cast
  field_simp
  ring

/-- A finite identity for the signed reciprocal Legendre kernel. -/
theorem finite_kernel (n : ℕ) :
    ∑ k ∈ range n, kernel n (k+1)/((k:ℚ)+1)^3 =
      5 * ∑ k ∈ range n, kernel (k+1) (k+1)/((k:ℚ)+1)^3 +
      2 * ∑ k ∈ range n, (1:ℚ)/((k:ℚ)+1)^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := sum_congr rfl (fun k hk => step n k (mem_range.mp hk))
    rw [sum_range_sub] at hd
    simp only [sub_div, sum_sub_distrib] at hd
    rw [sum_range_succ, sum_range_succ (f:=fun k => kernel (k+1) (k+1)/((k:ℚ)+1)^3),
      sum_range_succ (f:=fun k => (1:ℚ)/((k:ℚ)+1)^3)]
    rw [sub_eq_iff_eq_add.mp hd, ih, diag]
    simp only [cert, kernel, Nat.cast_zero, add_zero, mul_one]
    field_simp
    ring

theorem kernel_closed (n k : ℕ) (hk : k ≤ n) :
    kernel n k * (n.choose k : ℚ) * ((n+k).choose k : ℚ) = (-1:ℚ)^k := by
  induction k with
  | zero => simp [kernel]
  | succ k ih =>
    have hk' : k<n := by omega
    have e0 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_succ_right_eq n k)
    have e1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.succ_mul_choose_eq (n+k) k)
    simp only [Nat.cast_mul,Nat.cast_succ,Nat.cast_sub (by omega : k≤n),Nat.cast_add] at e0 e1
    simp only [Nat.succ_eq_add_one] at e1
    have hu : (n:ℚ)-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk'.ne')
    have hv : (n:ℚ)+k+1≠0 := by positivity
    have hj := ih (by omega)
    rw [kernel, pow_succ (-1:ℚ), ← hj, show n+(k+1)=n+k+1 by omega]
    field_simp [hu,hv]
    linear_combination (norm := ring_nf)
      -kernel n k*((k:ℚ)+1)*((n+k+1).choose (k+1):ℚ)*e0 +
      kernel n k*(n.choose k:ℚ)*((n:ℚ)-k)*e1

/-- Apéry's finite inverse-binomial identity, written with natural binomial coefficients. -/
theorem binomial_identity (n : ℕ) :
    ∑ i ∈ range n, ((-1:ℚ)^(i+1)) /
      (((i:ℚ)+1)^3 * (n.choose (i+1):ℚ) * ((n+(i+1)).choose (i+1):ℚ)) =
    5 * ∑ i ∈ range n, (-1:ℚ)^(i+1) /
      (((i:ℚ)+1)^3 * ((2*(i+1)).choose (i+1):ℚ)) +
    2 * ∑ i ∈ range n, (1:ℚ)/((i:ℚ)+1)^3 := by
  have f (m i : ℕ) (hi : i+1 ≤ m) :
      kernel m (i+1) / ((i:ℚ)+1)^3 =
      (-1:ℚ)^(i+1)/(((i:ℚ)+1)^3*(m.choose (i+1):ℚ)*((m+(i+1)).choose (i+1):ℚ)) := by
    have hm : (m.choose (i+1):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
    have hn : ((m+(i+1)).choose (i+1):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show i+1≤m+(i+1) by omega)).ne'
    rw [← kernel_closed m (i+1) hi]
    field_simp
  have e := finite_kernel n
  rw [sum_congr rfl (fun i hi => f n i (mem_range.mp hi)),
    sum_congr rfl (fun i _ => f (i+1) i le_rfl)] at e
  simpa only [Nat.choose_self,Nat.cast_one,mul_one,two_mul] using e

end Four.Apery
