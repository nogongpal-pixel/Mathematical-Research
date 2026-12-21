import LadderBox.RowHypotheses

/-! # Single-site cubic terms averaged over ordered sectors -/
noncomputable section
namespace LadderBox.OrderedGaps
open Finset Rates Real
open LadderBox.Sector (zetaNat average average_add average_sub)

private def singleCombination (x : ℝ) (v : Values) (n k p d e : ℝ) :=
  BX n k p d e * (log x * Scalar.I x) + X n k p d e * (v.A - v.K)
  - X₂ n k p d e * (2*v.B + Scalar.T x)
  + BY n k p d e * (log x * Scalar.I x⁻¹) - kY n k p d e * (2*v.A')
  - Y n k p d e * (v.B' + v.K') - Y₂ n k p d e * (Scalar.T x⁻¹)
  + BZ n k p d e * (log x * zetaNat 2/2) - Z n k p d e * (zetaNat 3/4)
  - Z₂ n k p d e * (3*zetaNat 3/4)
  + BW n k p d e * (log x * zetaNat 2) - W n k p d e * (zetaNat 3)
  - W₂ n k p d e * (2*zetaNat 3)

def singleMean (n : ℕ) (x : ℝ) (v : Values) :=
  mean n (BX n) * (log x * Scalar.I x) + mean n (X n) * (v.A - v.K)
  - mean n (X₂ n) * (2*v.B + Scalar.T x)
  + mean n (BY n) * (log x * Scalar.I x⁻¹) - mean n (kY n) * (2*v.A')
  - mean n (Y n) * (v.B' + v.K') - mean n (Y₂ n) * (Scalar.T x⁻¹)
  + mean n (BZ n) * (log x * zetaNat 2/2) - mean n (Z n) * (zetaNat 3/4)
  - mean n (Z₂ n) * (3*zetaNat 3/4)
  + mean n (BW n) * (log x * zetaNat 2) - mean n (W n) * (zetaNat 3)
  - mean n (W₂ n) * (2*zetaNat 3)

private theorem rate_split (c u v : ℝ) : c * (u - c*v) = c*u - c^2*v := by ring

set_option maxHeartbeats 2200000 in
theorem singleEntry_sum {n k p : ℕ} (hkp : k ≤ p) (hpn : p ≤ n) (x : ℝ) (v : Values) :
    (∑ a : Gap n, singleEntry n k p x v a) =
      singleCombination x v n k p (if k = p then 1 else 0) (if k+1 = p then 1 else 0) := by
  simp only [singleEntry, rate_split, sum_sub_distrib]
  rw [singleton_rate_sum hkp hpn, singleton_rate_sq_sum hkp hpn]
  unfold singleCombination singletonTotal BX BY BZ BW kY X₂ Y₂ Z₂ W₂ X Y Z W s₂_single
  ring

private theorem avg_right (n : ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    average n (fun a b => f a b * c) = average n f * c := by
  simp only [average, sum_mul, mul_assoc]

theorem average_singleEntry (n : ℕ) (x : ℝ) (v : Values) :
    average n (fun a b => ∑ u : Gap n, singleEntry n (min a b) (max a b) x v u) =
      singleMean n x v := by
  trans mean n (singleCombination x v n)
  · unfold mean average
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hm := max_le (Nat.le_of_lt_succ (mem_range.mp ha)) (Nat.le_of_lt_succ (mem_range.mp hb))
    have hd : min a b = max a b ↔ a = b := by omega
    have he : min a b + 1 = max a b ↔ a+1=b ∨ b+1=a := by omega
    simp only [singleEntry_sum min_le_max hm, hd, he]
  · simp only [mean, singleMean, singleCombination, average_add, average_sub, avg_right]

set_option maxHeartbeats 1000000 in
theorem average_all_rows (n : ℕ) (x : ℝ) (v : Values) :
    average n (fun a b => (∑ u : Gap n, singleEntry n (min a b) (max a b) x v u) +
      siteRows n (min a b) (max a b) (pairEntry x v)) =
      xy n x v + wz n x v + cross n v := by
  rw [average_add, average_singleEntry, pairEntry, average_siteRows]
  unfold singleMean xy wz cross
  ring

end LadderBox.OrderedGaps
end
