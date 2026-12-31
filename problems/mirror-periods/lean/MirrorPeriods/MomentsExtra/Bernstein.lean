module

public import MirrorPeriods.Moments.Signs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Falling factorial moments of the Bernstein approximants
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology

def bernWeight (f : PS) (m n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * diff f (m+j) (n-j)

variable (f : PS)

theorem bern_weight_sum (m n : ℕ) :
    ∑ j ∈ range (n+1), bernWeight f m n j = coeff m f := by
  induction n with
  | zero => simp [bernWeight, diff]
  | succ n ih =>
  rw [← ih, sum_range_succ', bernWeight, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
    Nat.sub_zero]
  have ht (j : ℕ) :
      bernWeight f m (n+1) (j+1) = bernWeight f (m+1) n j +
        (n.choose (j+1) : ℝ) * diff f (m+(j+1)) (n-j) := by
    simp [bernWeight, Nat.choose_succ_succ', add_mul, ← add_assoc, add_right_comm m 1]
  simp_rw [ht, sum_add_distrib, add_assoc]
  have he :
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * diff f (m+j) (n+1-j) =
        ∑ j ∈ range (n+1), (n.choose (j+1) : ℝ) * diff f (m+(j+1)) (n-j) +
          diff f m (n+1) := by
    rw [sum_range_succ', sum_range_succ (n := n)]
    simp
  rw [← he, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hj)), diff]
  simp [bernWeight, add_right_comm m 1, ← mul_add]

theorem bern_falling (k m n : ℕ) :
    ∑ j ∈ range (n+1), bernWeight f m n j * (j.descFactorial k : ℝ) =
      (n.descFactorial k : ℝ) * coeff (m+k) f := by
  induction k generalizing m n with
  | zero => simpa using bern_weight_sum f m n
  | succ k ih =>
  cases n with
  | zero => simp
  | succ n =>
  rw [sum_range_succ', Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, add_zero,
    Nat.succ_descFactorial_succ, Nat.cast_mul, mul_assoc, ← add_assoc m, add_right_comm m, ← ih (m+1) n,
    Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [bernWeight, Nat.succ_descFactorial_succ, Nat.add_sub_add_right, ← add_assoc m,
    add_right_comm m 1, Nat.cast_mul]
  rw [mul_mul_mul_comm, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul,
    mul_assoc, mul_assoc]

theorem lim_falling {r k : ℕ} (h : r ≤ k) :
    Tendsto (fun n : ℕ => (n.descFactorial r : ℝ) / (n : ℝ)^k) atTop
      (𝓝 (if r = k then (1 : ℝ) else 0)) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simpa using hi.pow (k+1)
  | succ r ih =>
  cases k with
  | zero => omega
  | succ k =>
  have ht : Tendsto (fun n : ℕ => ((n-r:ℕ):ℝ) / n) atTop (𝓝 1) := by
    have hv := (hi.const_mul (r:ℝ)).const_sub 1
    simp only [mul_zero, sub_zero] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_ge_atTop r, eventually_gt_atTop 0] with n hn hn'
    rw [Nat.cast_sub hn, sub_div, div_self (by positivity : (n:ℝ) ≠ 0), div_eq_mul_inv _ (n:ℝ)]
  simpa only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', Nat.succ_inj, one_mul,
    div_mul_div_comm] using ht.mul (ih (Nat.le_of_succ_le_succ h))

theorem lim_bern (k : ℕ) :
    Tendsto (fun n : ℕ => ∑ j ∈ range (n+1), bernWeight f 0 n j * ((j:ℝ)/n)^k) atTop
      (𝓝 (coeff k f)) := by
  have h := tendsto_finsetSum (range (k+1)) (fun r hr =>
    ((lim_falling (show r ≤ k from Nat.le_of_lt_succ (mem_range.mp hr))).const_mul
      (Nat.stirlingSecond k r : ℝ)).mul_const (coeff r f))
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_range,
    Nat.lt_succ_self, ite_true, Nat.stirlingSecond_self, Nat.cast_one, one_mul] at h
  refine h.congr fun n => ?_
  have ht (j : ℕ) : (j : ℝ)^k =
      ∑ i ∈ range (k+1), (k.stirlingSecond i : ℝ) * j.descFactorial i := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j k
  have ht' (j : ℕ) : ((j:ℝ) / n)^k =
      ∑ i ∈ range (k+1), ((k.stirlingSecond i : ℝ) / (n:ℝ)^k) * j.descFactorial i := by
    rw [div_pow, ht, div_eq_mul_inv, sum_mul]
    simp only [div_eq_mul_inv, mul_right_comm]
  simp only [ht', Finset.mul_sum]
  rw [sum_comm (s := range (n+1))]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [mul_left_comm (bernWeight f 0 n _) ((k.stirlingSecond r : ℝ) / (n:ℝ)^k)]
  rw [← mul_sum, bern_falling, zero_add]
  ring

end MirrorPeriods.Moments
