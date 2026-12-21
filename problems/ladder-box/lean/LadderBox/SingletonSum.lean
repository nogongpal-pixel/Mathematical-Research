import LadderBox.Expansion
import LadderBox.SingletonValue

/-! # Rate sums for the five single-gap types

We sum any weight with a discrete antiderivative vanishing in difference
at zero. The missing endpoints of the two chains can then be included
without separate restrictions on the sector. -/

namespace LadderBox.OrderedGaps
open Finset

variable {n k p : ℕ} {R : Type*} [CommRing R]

private theorem leftEvent (f : ℝ → R) (hf : f 0 = 0) (hk : k ≤ n) (X : R) :
    (∑ i : Fin n, if i.val + 1 = k then f k * X else 0) = f k * X := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 = k then f k * X else 0)]
  cases k with
  | zero => simp [hf]
  | succ a => simp [Nat.lt_of_succ_le hk]

private theorem rightEvent (f : ℝ → R) (hf : f 0 = 0) (hk : k ≤ n) (X : R) :
    (∑ i : Fin n, if i.val = k then f (n - (k : ℝ)) * X else 0) = f (n - (k : ℝ)) * X := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = k then f (n - (k : ℝ)) * X else 0)]
  rcases hk.eq_or_lt with rfl | h
  · simp [hf]
  · simp [h]

private theorem middleEvents (f F : ℝ → R) (hF : ∀ t, f t = F t - F (t - 1))
    (hkp : k ≤ p) (hp : p ≤ n) (W : R) :
    (∑ i : Fin n, if k < i.val ∧ i.val < p then f (n - (i.val : ℝ)) * W else 0) =
      (F ((n : ℝ) - k - 1) - F ((n : ℝ) - p) +
        f ((n : ℝ) - p) * (if k = p then 1 else 0)) * W := by
  rcases hkp.eq_or_lt with rfl | h
  · have hnone (i : Fin n) : ¬ (k < i.val ∧ i.val < k) := by omega
    simp only [hnone, if_false, sum_const_zero, if_true, mul_one, hF]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    if k < i ∧ i < p then f (n - (i : ℝ)) * W else 0), ← sum_filter]
  have hr : (range n).filter (fun i => k < i ∧ i < p) = Ico (k+1) p := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hr, ← sum_mul, if_neg h.ne, mul_zero, add_zero]
  congr 1
  trans ∑ i ∈ Ico (k+1) p, (-F ((n : ℝ) - ((i+1 : ℕ) : ℝ)) - -F ((n : ℝ) - i))
  · apply sum_congr rfl
    intro i _
    rw [hF, Nat.cast_add, Nat.cast_one, ← sub_sub]
    ring
  rw [sum_Ico_sub (fun i : ℕ => -F ((n : ℝ) - i)) h, Nat.cast_succ, ← sub_sub]
  ring

private theorem atAlpha (f : ℝ → R) (k p : ℕ) (i : Fin n) (X Y Z W : R) :
    f (gapRate n k p (false,i)) * kindValue (singletonKind k p (false,i)) X Y Z W =
      (if i.val + 1 = k then f k * X else 0) +
      (if i.val = k then f ((n : ℝ) - k) * (if k = p then Z else Y) else 0) +
      (if k < i.val ∧ i.val < p then f ((n : ℝ) - i.val) * W else 0) := by
  by_cases hl : i.val + 1 = k
  · subst k
    simp [gapRate, singletonKind, kindValue]
  by_cases hr : i.val = k
  · subst k
    by_cases he : i.val = p <;> simp [gapRate, singletonKind, kindValue, he]
  by_cases h : k < i.val ∧ i.val < p
  · simp [gapRate, singletonKind, kindValue, hl, hr, h, h.1.not_gt]
  simp [singletonKind, kindValue, hl, hr, h]

private theorem atBeta (f : ℝ → R) (k p : ℕ) (i : Fin n) (X Y Z W : R) :
    f (gapRate n k p (true,i)) * kindValue (singletonKind k p (true,i)) X Y Z W =
      (if i.val + 1 = p then f p * (if k = p then X else Z) else 0) +
      (if i.val = p then f ((n : ℝ) - p) * Z else 0) := by
  by_cases hl : i.val + 1 = p
  · subst p
    by_cases he : k = i.val + 1 <;> simp [gapRate, singletonKind, kindValue, he]
  by_cases hr : i.val = p
  · subst p
    simp [gapRate, singletonKind, kindValue]
  simp [singletonKind, kindValue, hl, hr]

/-- Sum of values with weight `f` evaluated on the raw gap rates. -/
theorem singleton_weight_sum (f F : ℝ → R) (hf : f 0 = 0)
    (hF : ∀ t, f t = F t - F (t - 1)) (hkp : k ≤ p) (hp : p ≤ n) (X Y Z W : R) :
    (∑ a : Gap n, f (gapRate n k p a) * kindValue (singletonKind k p a) X Y Z W) =
      let d : R := if k = p then 1 else 0
      let l := (n : ℝ) - k
      let r := (n : ℝ) - p
      f k * (1 + d) * X + f l * (1 - d) * Y +
        (f p * (1 - d) + f r * (1 + d)) * Z +
        (F (l - 1) - F r + f r * d) * W := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [atAlpha, atBeta, sum_add_distrib]
  have hk := hkp.trans hp
  rw [leftEvent f hf hp, rightEvent f hf hp, leftEvent f hf hk, rightEvent f hf hk,
    middleEvents f F hF hkp hp]
  rcases hkp.eq_or_lt with rfl | h
  · simp only [if_true]
    ring
  · simp only [if_neg h.ne]
    ring

/-- The rate column in the table of singleton terms, including ties. -/
theorem singleton_rate_sum (hkp : k ≤ p) (hp : p ≤ n) (X Y Z W : ℝ) :
    (∑ a : Gap n, gapRate n k p a * kindValue (singletonKind k p a) X Y Z W) =
      singletonTotal n k p X Y Z W := by
  rw [singleton_weight_sum (fun t => t) (fun t => t * (t + 1) / 2) rfl
    (fun _ => by ring) hkp hp]
  unfold singletonTotal
  ring

/-- The squared-rate column, with the correction for an empty W range. -/
theorem singleton_rate_sq_sum (hkp : k ≤ p) (hp : p ≤ n) (X Y Z W : ℝ) :
    (∑ a : Gap n, gapRate n k p a ^ 2 * kindValue (singletonKind k p a) X Y Z W) =
      let d : ℝ := if k = p then 1 else 0
      let l := (n : ℝ) - k
      let r := (n : ℝ) - p
      let s₂ := fun t : ℝ => t * (t + 1) * (2 * t + 1) / 6
      (k : ℝ) ^ 2 * (1 + d) * X + l ^ 2 * (1 - d) * Y +
        ((p : ℝ) ^ 2 * (1 - d) + r ^ 2 * (1 + d)) * Z +
        (s₂ (l - 1) - s₂ r + r ^ 2 * d) * W :=
  singleton_weight_sum (fun t => t ^ 2) (fun t => t * (t + 1) * (2 * t + 1) / 6)
    (by norm_num) (fun _ => by ring) hkp hp X Y Z W

/-- A form of the rate sum with complex coordinates for use under holomorphic integrals. -/
theorem singleton_rate_sum_complex (hkp : k ≤ p) (hp : p ≤ n) (X Y Z W : ℂ) :
    (∑ a : Gap n, (gapRate n k p a : ℂ) * kindValue (singletonKind k p a) X Y Z W) =
      let d : ℂ := if k = p then 1 else 0
      let l := (n : ℂ) - k
      let r := (n : ℂ) - p
      (k : ℂ) * (1 + d) * X + l * (1 - d) * Y +
        ((p : ℂ) * (1 - d) + r * (1 + d)) * Z +
        ((l * (l - 1) - r * (r + 1)) / 2 + r * d) * W := by
  rw [singleton_weight_sum (fun t => (t : ℂ)) (fun t => (t : ℂ) * (t + 1) / 2)
    Complex.ofReal_zero (fun _ => by push_cast; ring) hkp hp]
  push_cast
  ring

end LadderBox.OrderedGaps
