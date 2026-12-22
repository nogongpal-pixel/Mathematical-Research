import Base

/-! Normalization by the cumulative number of partitions. -/

noncomputable section
open Filter Finset
namespace Hook

theorem partSum_pos {p : ℤ → ℝ} (hp : valid p) (h0 : 0 < p 0) (n : ℕ) :
    0 < partSum p n := by
  exact sum_pos' (fun i _ => hp.2.2 _) ⟨0, mem_range.mpr (by omega), by simpa using h0⟩

theorem small_of_bound {p : ℤ → ℝ} (hp : valid p) (h0 : 0 < p 0)
    (hb : ∀ L : ℕ, 0 < L → ∀ᶠ n : ℕ in atTop, (L:ℝ) * p n ≤ 3 * partSum p n) :
    Tendsto (fun n : ℕ => p n / partSum p n) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (div_nonneg (hp.2.2 _) (partSum_pos hp h0 n).le), ?_⟩
  intro ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (3 / ε)
  have hL0 : (0:ℝ) < L := lt_trans (by positivity) hL
  have he : (3:ℝ) < L * ε := (div_lt_iff₀ hε).mp hL
  filter_upwards [hb L (Nat.cast_pos.mp hL0)] with n hn
  have hU := partSum_pos hp h0 n
  apply (div_lt_iff₀ hU).mpr
  apply lt_of_mul_lt_mul_left _ hL0.le
  rw [← mul_assoc]
  exact hn.trans_lt (mul_lt_mul_of_pos_right he hU)

theorem Mean.limit {p : ℤ → ℝ} {f : ℕ → ℝ} {c : ℝ}
    (h : Mean p f c) (hp : valid p) (h0 : 0 < p 0)
    (hs : Tendsto (fun n : ℕ => p n / partSum p n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => f n / partSum p n) atTop (nhds c) := by
  obtain ⟨K, hK⟩ := h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := hs.const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with n hn
  have hU := partSum_pos hp h0 n
  rw [Real.dist_eq, div_sub' hU.ne', mul_comm (partSum p n), abs_div,
    abs_of_pos hU]
  rw [← mul_div_assoc] at hn
  exact (div_le_div_of_nonneg_right (hK n) hU.le).trans_lt hn

end Hook
