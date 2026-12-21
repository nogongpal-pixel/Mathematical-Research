import LadderBox.RowWeight
import LadderBox.RateMoments

/-! # Summing the 17 two-gap events with arbitrary scalar values -/
noncomputable section
namespace LadderBox.OrderedGaps
open Finset Rates
variable {n k p : ℕ}

/-- The two copies of each F1 event have the same scalar. The three F8
events also share their scalar. All other values are independent. -/
def pairRowValue (w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : ℝ) (r : PairRow) : ℝ :=
  match r with
  | .f1aF | .f1aT => w1a
  | .f1bF | .f1bT => w1b
  | .f2 => w2
  | .f3 => w3
  | .f4 => w4
  | .f5 => w5
  | .f6 => w6
  | .f7 => w7
  | .f8m | .f8a | .f8b => w8
  | .f9 => w9
  | .f10 => w10
  | .f11 => w11
  | .f12 => w12

def combinedRates (n k p d e : ℝ) (w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : ℝ) :=
  F₁ n k p d e * (w1a+w1b) + F₂ n k p d e * w2 + F₃ n k p d e * w3 +
  F₄ n k p d e * w4 + F₅ n k p d e * w5 + F₆ n k p d e * w6 +
  F₇ n k p d e * w7 + F₈ n k p d e * w8 + F₉ n k p d e * w9 +
  F₁₀ n k p d e * w10 + F₁₁ n k p d e * w11 + F₁₂ n k p d e * w12

set_option maxHeartbeats 1200000 in
private theorem sum_rows (f : PairRow → ℝ) :
    (∑ r, f r) =
    f .f1aF + f .f1aT + f .f1bF + f .f1bT + f .f2 +
    f .f3 + f .f4 + f .f5 + f .f6 + f .f7 +
    f .f8m + f .f8a + f .f8b + f .f9 + f .f10 +
    f .f11 + f .f12 := by
  have h : (univ : Finset PairRow) =
      {.f1aF, .f1aT, .f1bF, .f1bT, .f2, .f3, .f4, .f5, .f6, .f7, .f8m, .f8a, .f8b, .f9, .f10, .f11, .f12} := by decide
  rw [h]
  simp
  ring

set_option maxHeartbeats 2000000 in
theorem pair_row_totals (hkp : k ≤ p) (hpn : p ≤ n)
    (w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : ℝ) :
    (∑ r : PairRow, rowWeight r n k p * pairRowValue w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 r) =
    combinedRates n k p (if k = p then 1 else 0) (if k+1 = p then 1 else 0)
      w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 := by
  rw [sum_rows]
  simp only [row_weight hkp hpn, rawWeight, pairRowValue, combinedRates, F₁, F₂, F₃, F₄, F₅, F₆,
    F₈, F₉, F₁₀, F₁₁]
  rcases show k = p ∨ k + 1 = p ∨ k + 2 ≤ p by omega with rfl | h | h <;>
    simp (disch := omega) only [if_true, if_pos, if_neg] <;> ring

/-- Sum over sites first, as in the local logarithm expansion. -/
def siteRows (n k p : ℕ) (w : PairRow → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ r : PairRow, if rowSite r k p i then
    gapRate n k p (rowLeft r i) * gapRate n k p (rowRight r i) * w r else 0

theorem siteRows_eq (n k p : ℕ) (w : PairRow → ℝ) :
    siteRows n k p w = ∑ r : PairRow, rowWeight r n k p * w r := by
  rw [siteRows, sum_comm]
  simp only [rowWeight, sum_mul, ite_mul, zero_mul]

theorem siteRows_total (hkp : k ≤ p) (hpn : p ≤ n)
    (w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : ℝ) :
    siteRows n k p (pairRowValue w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12) =
    combinedRates n k p (if k = p then 1 else 0) (if k+1 = p then 1 else 0)
      w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 :=
  (siteRows_eq _ _ _ _).trans (pair_row_totals hkp hpn w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12)


private theorem average_right (n : ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    LadderBox.Sector.average n (fun a b => f a b * c) =
      LadderBox.Sector.average n f * c := by
  simp only [LadderBox.Sector.average, sum_mul, mul_assoc]

theorem average_siteRows (n : ℕ) (w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : ℝ) :
    LadderBox.Sector.average n (fun a b =>
      siteRows n (min a b) (max a b) (pairRowValue w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12)) =
    mean n (F₁ n) * (w1a+w1b) + mean n (F₂ n) * w2 + mean n (F₃ n) * w3 +
    mean n (F₄ n) * w4 + mean n (F₅ n) * w5 + mean n (F₆ n) * w6 +
    mean n (F₇ n) * w7 + mean n (F₈ n) * w8 + mean n (F₉ n) * w9 +
    mean n (F₁₀ n) * w10 + mean n (F₁₁ n) * w11 + mean n (F₁₂ n) * w12 := by
  trans mean n (fun k p d e => combinedRates n k p d e w1a w1b w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12)
  · unfold mean LadderBox.Sector.average
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hm := max_le (Nat.le_of_lt_succ (mem_range.mp ha)) (Nat.le_of_lt_succ (mem_range.mp hb))
    have hd : min a b = max a b ↔ a = b := by omega
    have he : min a b + 1 = max a b ↔ a+1=b ∨ b+1=a := by omega
    simp only [siteRows_total min_le_max hm, hd, he]
  · simp only [mean, combinedRates, LadderBox.Sector.average_add, average_right]

end LadderBox.OrderedGaps
end
