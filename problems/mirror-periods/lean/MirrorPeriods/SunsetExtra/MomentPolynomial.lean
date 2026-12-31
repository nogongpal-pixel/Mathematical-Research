module

public import MirrorPeriods.SunsetExtra.Multinomial

/-!
# Walk moments as polynomials in inverse dimension
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset

/-- Finite differences at zero, indexed first by the order of the difference. -/
def walkDiff : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | j+1, m => ∑ k ∈ range m, (m.choose k : ℝ)^2 * walkDiff j k

/-- The factor after extracting the leading power of inverse dimension. -/
def walkPolynomial (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (m+1), walkDiff j m / (j.factorial : ℝ) *
    t^(m-j) * ∏ i ∈ range j, (1 - i*t)

theorem walkDiff_zero {j m : ℕ} (h : m < j) : walkDiff j m = 0 := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rw [walkDiff]
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    rw [ih (show k < j by omega),mul_zero]

private theorem choose_step (n m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (m+1), f j * ((n+1).choose j : ℝ)) =
      (∑ j ∈ range (m+1), f j * (n.choose j : ℝ)) +
      ∑ j ∈ range m, f (j+1) * (n.choose j : ℝ) := by
  rw [sum_range_succ',sum_range_succ' (fun j => f j * (n.choose j : ℝ))]
  simp only [Nat.choose_succ_succ,Nat.cast_add,mul_add,sum_add_distrib,Nat.choose_zero_right]
  ring

theorem rawMoment_expansion (n m : ℕ) :
    rawMoment n m =
      ∑ j ∈ range (m+1), walkDiff j m * (n.choose j : ℝ) := by
  induction n generalizing m with
  | zero =>
    rw [sum_range_succ']
    simp [rawMoment,height,walk,walkDiff]
    exact zero_pow_eq m
  | succ n ih =>
    rw [rawMoment_succ,sum_range_succ,Nat.choose_self,choose_step n m (fun j => walkDiff j m)]
    simp only [Nat.cast_one,one_pow,one_mul]
    rw [add_comm,ih m]
    congr 1
    simp only [walkDiff,sum_mul]
    rw [sum_comm (s := range m) (t := range m)]
    apply sum_congr rfl
    intro k hk
    rw [ih k,mul_sum]
    simp_rw [← mul_assoc]
    apply sum_subset (range_mono (Nat.succ_le_of_lt (mem_range.mp hk)))
    intro j _ hj
    rw [walkDiff_zero (Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))),mul_zero,zero_mul]

private theorem cast_desc (n j : ℕ) :
    (n.descFactorial j : ℝ) = ∏ i ∈ range j, ((n:ℝ) - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ,prod_range_succ_comm,← ih,Nat.cast_mul]
    by_cases h : j ≤ n
    · rw [Nat.cast_sub h]
    simp [Nat.descFactorial_of_lt (lt_of_not_ge h)]

private theorem cast_choose_scaled (n j : ℕ) (hn : 0 < n) :
    (n.choose j : ℝ) * ((n:ℝ)⁻¹)^j =
      (j.factorial:ℝ)⁻¹ * ∏ i ∈ range j, (1 - i*(n:ℝ)⁻¹) := by
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h : ∀ i : ℕ, 1 - i * (n:ℝ)⁻¹ = ((n:ℝ)-i) * (n:ℝ)⁻¹ :=
    fun i => by rw [sub_mul,mul_inv_cancel₀ hn']
  simp_rw [h,prod_mul_distrib,← cast_desc,prod_const,card_range,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [← mul_assoc,inv_mul_cancel_left₀ (by positivity)]

/-- Every fixed moment is a polynomial in inverse dimension with
a zero of order at least the moment index. -/
theorem moment_polynomial {n : ℕ} (hn : 0 < n) (m : ℕ) :
    moment n m = ((n:ℝ)⁻¹)^m * walkPolynomial m ((n:ℝ)⁻¹) := by
  rw [moment_eq_raw,rawMoment_expansion,div_eq_mul_inv,← inv_pow,
    show 2*m = m + m by omega,pow_add,walkPolynomial,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := Nat.sub_add_cancel (mem_range_succ_iff.mp hj)
  have hp := pow_add ((n:ℝ)⁻¹) (m-j) j
  rw [h] at hp
  conv_lhs => rhs; lhs; rw [hp]
  have he := cast_choose_scaled n j hn
  rw [div_eq_mul_inv]
  linear_combination walkDiff j m * ((n:ℝ)⁻¹)^m * ((n:ℝ)⁻¹)^(m-j) * he

theorem walkPolynomial_analytic (m : ℕ) : AnalyticAt ℝ (walkPolynomial m) 0 := by
  unfold walkPolynomial
  fun_prop

theorem walkPolynomial_one (t : ℝ) : walkPolynomial 1 t = 1 := by
  norm_num [walkPolynomial,walkDiff,Finset.sum_range_succ,Finset.prod_range_succ]

theorem walkPolynomial_two (t : ℝ) : walkPolynomial 2 t = 2 - t := by
  norm_num [walkPolynomial,walkDiff,Finset.sum_range_succ,Finset.prod_range_succ,
    Nat.choose,Nat.factorial]
  ring

theorem walkPolynomial_three (t : ℝ) : walkPolynomial 3 t = 6 - 9*t + 4*t^2 := by
  norm_num [walkPolynomial,walkDiff,Finset.sum_range_succ,Finset.prod_range_succ,
    Nat.choose,Nat.factorial]
  ring

theorem walkPolynomial_four (t : ℝ) :
    walkPolynomial 4 t = 24 - 72*t + 82*t^2 - 33*t^3 := by
  norm_num [walkPolynomial,walkDiff,Finset.sum_range_succ,Finset.prod_range_succ,
    Nat.choose,Nat.factorial]
  ring

end MirrorPeriods.Sunset
