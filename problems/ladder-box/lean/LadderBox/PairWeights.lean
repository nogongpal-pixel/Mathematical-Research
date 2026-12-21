import LadderBox.BulkAverage

/-! # Weights of the two-gap terms

The arguments are `n k p d e`, with counts sorted in increasing order
and `d,e` the indicators of a tie or a difference of one, respectively.
The polynomial versions of the two interval sums are verified below. -/

noncomputable section
namespace LadderBox.Rates
open Finset

def F₁ (_n k _p d _e : ℝ) := k * (k - 1) * (1 + d)
def F₂ (_n _k p _d e : ℝ) := p * (p - 1) * e
def F₃ (_n k _p d _e : ℝ) := k ^ 2 * d
def F₄ (n k _p d _e : ℝ) := k * (n - k) * (1 - d)
def F₅ (n k p _d e : ℝ) := (n - k) * p * e
def F₆ (n k _p d e : ℝ) := (n - k) * (n - k - 1) * (1 - d - e)

def productPrefix (t : ℝ) := t * (t + 1) * (t + 2) / 3
def squarePrefix (t : ℝ) := t * (t + 1) * (2 * t + 1) / 6

def F₇ (n k p d e : ℝ) :=
  (productPrefix (n - k - 2) - productPrefix (n - p)) * (1 - d - e)

/-- The two rows with polynomial `1 + ab` contribute jointly. -/
def F₈ (n k p d e : ℝ) :=
  p * (p - 1) * (1 - d - e) + (n - k) * (n - k - 1) * e +
    (n - p) * (n - p - 1) * (1 + d)

def F₉ (n _k p d e : ℝ) := p * (n - p + 1) * (1 - d - e)
def F₁₀ (n _k p d _e : ℝ) := (n - p) ^ 2 * d
def F₁₁ (n _k p d _e : ℝ) := (n - p) ^ 2 * (1 - d)
def F₁₂ (n _k p _d _e : ℝ) := squarePrefix (n - p - 1)

private theorem productPrefix_range (m : ℕ) :
    ∑ j ∈ range m, (j : ℝ) * (j + 1) = productPrefix ((m : ℝ) - 1) := by
  induction m with
  | zero => norm_num [productPrefix]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold productPrefix
    ring

/-- The interval is empty at separations zero, one and two. -/
theorem F₇_eq_sum {n k p : ℕ} (hkp : k ≤ p) (hpn : p ≤ n) :
    F₇ n k p (if k = p then 1 else 0) (if k + 1 = p then 1 else 0) =
      ∑ j ∈ Ico (n - p + 1) (n - k - 1), (j : ℝ) * (j + 1) := by
  by_cases h : k + 2 ≤ p
  · have hk : k ≤ n := hkp.trans hpn
    rw [sum_Ico_eq_sub _ (by omega), productPrefix_range, productPrefix_range]
    rw [Nat.cast_sub (show 1 ≤ n - k by omega), Nat.cast_sub hk,
      Nat.cast_add, Nat.cast_sub hpn, Nat.cast_one]
    simp only [F₇, if_neg (show k ≠ p by omega), if_neg (show k + 1 ≠ p by omega)]
    unfold productPrefix
    ring
  rw [Ico_eq_empty_of_le (by omega), sum_empty]
  rcases show k = p ∨ k + 1 = p by omega with rfl | rfl <;> simp [F₇]

private theorem squarePrefix_range (m : ℕ) :
    ∑ j ∈ range m, (j : ℝ) ^ 2 = squarePrefix ((m : ℝ) - 1) := by
  induction m with
  | zero => norm_num [squarePrefix]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold squarePrefix
    ring

/-- The positive tail, with no contribution when `p = n`. -/
theorem F₁₂_eq_sum {n p : ℕ} (hpn : p ≤ n) (k d e : ℝ) :
    F₁₂ n k p d e = ∑ j ∈ Ico 1 (n - p), (j : ℝ) ^ 2 := by
  rcases hpn.eq_or_lt with rfl | h
  · simp [F₁₂, squarePrefix]
  rw [sum_Ico_eq_sub _ (show 1 ≤ n - p by omega), squarePrefix_range, Nat.cast_sub hpn]
  simp [F₁₂]

end LadderBox.Rates
end
