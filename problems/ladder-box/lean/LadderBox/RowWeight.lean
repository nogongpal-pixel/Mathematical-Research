import LadderBox.PairRows
import LadderBox.RowWeightTools

/-! # Counting the products of gap rates at all active sites -/

noncomputable section
namespace LadderBox.OrderedGaps
open Finset

variable {n k p : ℕ} {i : Fin n} {r : PairRow}

/-- The full multiplicity of one oriented row in an ordered sector. -/
def rowWeight (r : PairRow) (n k p : ℕ) :=
  ∑ i : Fin n, if rowSite r k p i then
    gapRate n k p (rowLeft r i) * gapRate n k p (rowRight r i) else 0

/-- For the two ranges the factors depend on the position. For the other
rows the active position, if present, is fixed by the ordered counts. -/
def rowProduct (r : PairRow) (n k p i : ℝ) :=
  match r with
  | .f1aF | .f1aT | .f1bF | .f1bT => k*(k-1)
  | .f2 | .f8m => p*(p-1)
  | .f3 => k^2
  | .f4 => k*(n-k)
  | .f5 => (n-k)*p
  | .f6 | .f8a => (n-k)*(n-k-1)
  | .f7 => (n-i)*(n-i+1)
  | .f8b => (n-p)*(n-p-1)
  | .f9 => p*(n-p+1)
  | .f10 | .f11 => (n-p)^2
  | .f12 => (n-i)^2

set_option maxHeartbeats 2000000 in
theorem row_product (hkp : k ≤ p) (hpn : p ≤ n) (hs : rowSite r k p i) :
    gapRate n k p (rowLeft r i) * gapRate n k p (rowRight r i) =
    rowProduct r n k p i.val := by
  cases r <;> simp only [rowSite] at hs
  all_goals dsimp [gapRate, rowLeft, rowRight, leftGap, rightGap, rowShape, rowProduct,
    previousSite, followingSite]
  all_goals try rw [min_eq_left (show i.val+1 ≤ n-1 by omega)]
  all_goals split_ifs <;> try omega
  all_goals try rw [Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
  all_goals try rw [show k = i.val + 2 by omega]
  all_goals try rw [show k = i.val + 1 by omega]
  all_goals try rw [show k = i.val by omega]
  all_goals try rw [show p = i.val + 2 by omega]
  all_goals try rw [show p = i.val + 1 by omega]
  all_goals try rw [show p = i.val by omega]
  all_goals try rw [show i.val = k + 1 by omega]
  all_goals try rw [show i.val = p + 1 by omega]
  all_goals push_cast
  all_goals ring

def rawWeight (r : PairRow) (n k p : ℕ) : ℝ :=
  let K := (k : ℝ)
  let P := (p : ℝ)
  let l := (n : ℝ) - k
  let b := (n : ℝ) - p
  let d : ℝ := if k = p then 1 else 0
  let e : ℝ := if k + 1 = p then 1 else 0
  match r with
  | .f1aF | .f1bF => K*(K-1)
  | .f1aT | .f1bT => if k = p then K*(K-1) else 0
  | .f2 => if k + 1 = p then P*(P-1) else 0
  | .f3 => if k = p then K^2 else 0
  | .f4 => if k < p then K*l else 0
  | .f5 => if k + 1 = p then l*P else 0
  | .f6 => if k + 2 ≤ p then l*(l-1) else 0
  | .f7 => Rates.F₇ n k p d e
  | .f8m => if k + 2 ≤ p then P*(P-1) else 0
  | .f8a => if p ≤ k + 1 then l*(l-1) else 0
  | .f8b => b*(b-1)
  | .f9 => if k + 2 ≤ p then P*(b+1) else 0
  | .f10 => if k = p then b^2 else 0
  | .f11 => if k < p then b^2 else 0
  | .f12 => Rates.F₁₂ n k p d e


private theorem weight_f1aF (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f1aF n k p = rawWeight .f1aF n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k-2) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hb : 2 ≤ k := by
      by_contra hb
      rcases show k = 0 ∨ k = 1 by omega with hz | hz <;> simp [hz] at hc
    exact ⟨⟨k-2, by omega⟩, by simp only [rowSite]; omega⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    rfl

private theorem weight_f1aT (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f1aT n k p = rawWeight .f1aT n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k-2) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k = p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    have hb : 2 ≤ k := by
      by_contra hb
      rcases show k = 0 ∨ k = 1 by omega with hz | hz <;> simp [hz] at hc
    exact ⟨⟨k-2, by omega⟩, by simp only [rowSite]; omega⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k = p by omega)).symm

private theorem weight_f1bF (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f1bF n k p = rawWeight .f1bF n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k-1) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hb : 2 ≤ k := by
      by_contra hb
      rcases show k = 0 ∨ k = 1 by omega with hz | hz <;> simp [hz] at hc
    exact ⟨⟨k-1, by omega⟩, by simp only [rowSite]; omega⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    rfl

private theorem weight_f1bT (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f1bT n k p = rawWeight .f1bT n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k-1) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k = p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    have hb : 2 ≤ k := by
      by_contra hb
      rcases show k = 0 ∨ k = 1 by omega with hz | hz <;> simp [hz] at hc
    exact ⟨⟨k-1, by omega⟩, by simp only [rowSite]; omega⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k = p by omega)).symm

private theorem weight_f2 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f2 n k p = rawWeight .f2 n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k-1) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k + 1 = p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    have hb : 2 ≤ p := by
      by_contra hb
      rcases show p = 0 ∨ p = 1 by omega with hz | hz <;> simp [hz] at hc
    exact ⟨⟨k-1, by omega⟩, by simp only [rowSite]; omega⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k + 1 = p by omega)).symm

private theorem weight_f3 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f3 n k p = rawWeight .f3 n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k-1) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k = p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    have hb : 0 < k := by
      by_contra hb
      simp [show k = 0 by omega] at hc
    exact ⟨⟨k-1, by omega⟩, by simp only [rowSite]; omega⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k = p by omega)).symm

private theorem weight_f4 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f4 n k p = rawWeight .f4 n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k < p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    have hb : 0 < k := by
      by_contra hb
      simp [show k = 0 by omega] at hc
    exact ⟨⟨k, by omega⟩, ⟨rfl, hb, hg⟩⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k < p by omega)).symm

private theorem weight_f5 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f5 n k p = rawWeight .f5 n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k + 1 = p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    exact ⟨⟨k, by omega⟩, ⟨rfl, hg⟩⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k + 1 = p by omega)).symm

private theorem weight_f6 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f6 n k p = rawWeight .f6 n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k+1) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k + 2 ≤ p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    exact ⟨⟨k+1, by omega⟩, ⟨rfl, hg⟩⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k + 2 ≤ p by omega)).symm

private theorem weight_f7 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f7 n k p = rawWeight .f7 n k p := by
  unfold rowWeight
  refine consecutive_sites_sum hkp hpn _ (fun _ => Iff.rfl) ?_
  exact fun i hi => row_product hkp hpn hi

private theorem weight_f8m (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f8m n k p = rawWeight .f8m n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (p-2) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k + 2 ≤ p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    exact ⟨⟨p-2, by omega⟩, by simp only [rowSite]; omega⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k + 2 ≤ p by omega)).symm

private theorem weight_f8a (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f8a n k p = rawWeight .f8a n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k+1) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : p ≤ k+1 := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    have hb : k + 2 ≤ n := by
      by_contra hb
      rcases show n = k ∨ n = k+1 by omega with hz | hz <;> rw [hz] at hc <;> push_cast at hc <;>
        exact hc (by ring)
    exact ⟨⟨k+1, by omega⟩, ⟨rfl, hg⟩⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show p ≤ k+1 by omega)).symm

private theorem weight_f8b (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f8b n k p = rawWeight .f8b n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (p+1) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hb : p + 2 ≤ n := by
      by_contra hb
      rcases show n = p ∨ n = p+1 by omega with hz | hz <;> rw [hz] at hc <;> push_cast at hc <;>
        exact hc (by ring)
    exact ⟨⟨p+1, by omega⟩, rfl⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    rfl

private theorem weight_f9 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f9 n k p = rawWeight .f9 n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (p-1) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k + 2 ≤ p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    exact ⟨⟨p-1, by omega⟩, by simp only [rowSite]; omega⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k + 2 ≤ p by omega)).symm

private theorem weight_f10 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f10 n k p = rawWeight .f10 n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (k) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k = p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    have hb : p < n := by
      by_contra hb
      simp [show n = p by omega] at hc
    exact ⟨⟨k, by omega⟩, ⟨rfl, hg⟩⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k = p by omega)).symm

private theorem weight_f11 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f11 n k p = rawWeight .f11 n k p := by
  unfold rowWeight
  refine one_site_sum _ _ (p) (fun i hi => by simp only [rowSite] at hi; omega) ?_ ?_
  · intro hc
    simp only [rawWeight] at hc
    have hg : k < p := by
      by_contra hg
      exact hc (if_neg hg)
    rw [if_pos hg] at hc
    have hb : p < n := by
      by_contra hb
      simp [show n = p by omega] at hc
    exact ⟨⟨p, by omega⟩, ⟨rfl, hg⟩⟩
  · intro i hi
    rw [row_product hkp hpn hi]
    simp only [rowSite] at hi
    exact (if_pos (show k < p by omega)).symm

private theorem weight_f12 (hkp : k ≤ p) (hpn : p ≤ n) :
    rowWeight .f12 n k p = rawWeight .f12 n k p := by
  unfold rowWeight
  refine positive_sites_sum hpn _ (fun _ => Iff.rfl) ?_ k 0 0
  exact fun i hi => row_product hkp hpn hi

theorem row_weight (hkp : k ≤ p) (hpn : p ≤ n) (r : PairRow) :
    rowWeight r n k p = rawWeight r n k p := by
  cases r
  · exact weight_f1aF hkp hpn
  · exact weight_f1aT hkp hpn
  · exact weight_f1bF hkp hpn
  · exact weight_f1bT hkp hpn
  · exact weight_f2 hkp hpn
  · exact weight_f3 hkp hpn
  · exact weight_f4 hkp hpn
  · exact weight_f5 hkp hpn
  · exact weight_f6 hkp hpn
  · exact weight_f7 hkp hpn
  · exact weight_f8m hkp hpn
  · exact weight_f8a hkp hpn
  · exact weight_f8b hkp hpn
  · exact weight_f9 hkp hpn
  · exact weight_f10 hkp hpn
  · exact weight_f11 hkp hpn
  · exact weight_f12 hkp hpn

end LadderBox.OrderedGaps
end
