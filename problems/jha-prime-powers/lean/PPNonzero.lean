import PPInstances

namespace Four.Tower
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem certifiedBernoulli (values : ℕ → ℚ) {N : ℕ}
    (h : ∀ i < N, partialSum (fun k => (Nat.choose (i+1) k : ℚ) * values k) (i+1)
      = if i=0 then 1 else 0) {j : ℕ} (hj : j<N) : bernoulli j = values j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have he := h j hj
    rw [prefix_eq, total, sum_range_succ] at he
    have hb := sum_bernoulli (j+1)
    rw [sum_range_succ] at hb
    have sum_eq : (∑ i ∈ range j, (Nat.choose (j+1) i : ℚ)*bernoulli i) =
      ∑ i ∈ range j, (Nat.choose (j+1) i : ℚ)*values i := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)]
    rw [sum_eq] at hb
    simp only [show (j+1=1) ↔ j=0 by omega] at hb
    have hc : (Nat.choose (j+1) j : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : j≤j+1)).ne'
    apply mul_left_cancel₀ hc
    exact add_left_cancel (hb.trans he.symm)

private def table : ℕ → ℚ
  | 0 => 1
  | 1 => -1/2
  | 2 => 1/6
  | 4 => -1/30
  | 6 => 1/42
  | 8 => -1/30
  | 10 => 5/66
  | _ => 0

private theorem table_correct {i : ℕ} (hi : i < 11) : bernoulli i = table i := by
  apply certifiedBernoulli table _ hi
  intro i hi
  interval_cases i <;> decide +kernel


theorem bernoulli_truncation_11_1 : Conclusion 11 1 (correction 11) := by
  have hb : bernoulli 8 = -1/30 := table_correct (by decide : 8<11)
  rw [correction_eq (by decide) (by decide) _ hb 1331 (by decide +kernel)]
  exact checkTruncation_sound (by decide +kernel)

theorem bernoulli_truncation_11_2 : Conclusion 11 2 (correction 11) := by
  have hb : bernoulli 8 = -1/30 := table_correct (by decide : 8<11)
  rw [correction_eq (by decide) (by decide) _ hb 1331 (by decide +kernel)]
  exact checkTruncation_sound (by decide +kernel)

theorem bernoulli_truncation_13_1 : Conclusion 13 1 (correction 13) := by
  have hb : bernoulli 10 = 5/66 := table_correct (by decide : 10<11)
  rw [correction_eq (by decide) (by decide) _ hb 17576 (by decide +kernel)]
  exact checkTruncation_sound (by decide +kernel)

theorem bernoulli_truncation_13_2 : Conclusion 13 2 (correction 13) := by
  have hb : bernoulli 10 = 5/66 := table_correct (by decide : 10<11)
  rw [correction_eq (by decide) (by decide) _ hb 17576 (by decide +kernel)]
  exact checkTruncation_sound (by decide +kernel)

end Four.Tower
