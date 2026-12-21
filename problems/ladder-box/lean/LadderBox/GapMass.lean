import LadderBox.Expansion
import LadderBox.Bessel
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Product of all spacing rates and the normalized binomial sector weight
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n k p : ℕ}

/-- The k negative sites contribute k!, and the remaining sites contribute
(n-k)! in the reverse order. -/
private theorem rateProduct_nat (hk : k ≤ n) :
    (∏ i ∈ range n, if i < k then i + 1 else n - i) =
      k.factorial * (n - k).factorial :=
  let f := fun i => if i < k then i + 1 else n - i
  have h₁ : ∏ i ∈ range k, f i = k.factorial :=
    (prod_congr rfl fun i hi => if_pos (mem_range.mp hi)).trans
      (prod_range_add_one_eq_factorial k)
  have h₂ : ∏ i ∈ range (n - k), f (k + i) = (n - k).factorial :=
    calc
      _ = ∏ i ∈ range (n - k), ((n - k) - 1 - i + 1) :=
        prod_congr rfl fun i hi => by
          have h := mem_range.mp hi
          simp only [f, if_neg (Nat.not_lt.mpr (Nat.le_add_right k i))]
          omega
      _ = ∏ i ∈ range (n - k), (i + 1) :=
        prod_range_reflect (fun j => j + 1) _
      _ = _ := prod_range_add_one_eq_factorial _
  calc
    _ = ∏ i ∈ range (k + (n - k)), f i := by rw [Nat.add_sub_of_le hk]
    _ = _ := by rw [prod_range_add, h₁, h₂]

theorem rateProduct_side (hk : k ≤ n) :
    (∏ i : Fin n, if i.val < k then (i.val : ℝ) + 1 else (n : ℝ) - i.val) =
      (k.factorial : ℝ) * (n - k).factorial :=
  let f := fun i : ℕ => if i < k then (i : ℝ) + 1 else (n : ℝ) - i
  calc
    _ = ∏ i ∈ range n, f i := Fin.prod_univ_eq_prod_range f n
    _ = ∏ i ∈ range n, ((if i < k then i + 1 else n - i : ℕ) : ℝ) :=
      prod_congr rfl fun i hi => by
        simp only [f, apply_ite Nat.cast, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (mem_range.mp hi).le]
    _ = _ := by rw [← Nat.cast_prod, rateProduct_nat hk, Nat.cast_mul]

theorem prod_gapRate (hk : k ≤ n) (hp : p ≤ n) :
    (∏ a, gapRate n k p a) =
      (k.factorial : ℝ) * (n - k).factorial * p.factorial * (n - p).factorial :=
  have hk' : (∏ i : Fin n, gapRate n k p (false, i)) =
      (k.factorial : ℝ) * (n - k).factorial := rateProduct_side hk
  have hp' : (∏ i : Fin n, gapRate n k p (true, i)) =
      (p.factorial : ℝ) * (n - p).factorial := rateProduct_side hp
  by rw [Fintype.prod_prod_type, Fintype.prod_bool, hk', hp', mul_comm, ← mul_assoc]

/-- The coefficient in the gap model cancels the product of normalized
exponential rates. Zero counts and empty halves are allowed. -/
theorem besselC_choose_mul_prod_gapRate (hk : k ≤ n) (hp : p ≤ n) :
    besselC n * ((n.choose k : ℝ) * n.choose p / 4 ^ n) * (∏ a, gapRate n k p a) = 1 := by
  rw [besselC, prod_gapRate hk hp, Nat.cast_choose ℝ hk, Nat.cast_choose ℝ hp]
  field_simp [Nat.factorial_ne_zero]

theorem gapRate_normalization (hk : k ≤ n) (hp : p ≤ n) :
    ((2 : ℝ) ^ n / n.factorial) ^ 2 * ((n.choose k : ℝ) * n.choose p / 4 ^ n) *
      (∏ a, gapRate n k p a) = 1 :=
  have hC : ((2 : ℝ) ^ n / n.factorial) ^ 2 = besselC n := by
    rw [div_pow, pow_right_comm (2 : ℝ) n 2, show (2 : ℝ) ^ 2 = 4 by norm_num, besselC]
  by rw [hC, besselC_choose_mul_prod_gapRate hk hp]

/-- The unsorted weight is unchanged when the two lists are exchanged. -/
theorem gapRate_normalization_sorted (hk : k ≤ n) (hp : p ≤ n) :
    besselC n * ((n.choose k : ℝ) * n.choose p / 4 ^ n) *
      (∏ a, gapRate n (min k p) (max k p) a) = 1 :=
  if h : k ≤ p then by
    rw [min_eq_left h, max_eq_right h, besselC_choose_mul_prod_gapRate hk hp]
  else by
    rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h),
      mul_comm (n.choose k : ℝ), besselC_choose_mul_prod_gapRate hp hk]

end LadderBox.OrderedGaps
