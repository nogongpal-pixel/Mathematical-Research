import Growth
import Bridge
import Gap

noncomputable section
namespace Hook
open Filter Finset

variable {M : ℕ} {S : Finset ℕ}

theorem coeff_one (M : ℕ) (S : Finset ℕ) : coeff M S 1 = (S.card : ℝ) / M := by
  simp [coeff, offsets, div_eq_mul_inv]

theorem congr_limit (hM : 1 < M) (hS : ∀ s ∈ S, s < M) (hs : 1 ∈ S) (t : ℕ) :
    Tendsto (fun n => congrHooks M S t n / partSum (pCount M S) n)
      atTop (nhds (coeff M S t)) := by
  have h1 : allowed M S 1 := ⟨by decide, by rwa [Nat.mod_eq_of_lt hM]⟩
  exact (congr_mean hM hS hs t).limit (pCount_valid h1) (base_pos _ _) (growth h1)

theorem congr_ratio (hM : 1 < M) (hS : ∀ s ∈ S, s < M) (hs : 1 ∈ S) (t : ℕ) :
    Tendsto (fun n => congrHooks M S t n / congrHooks M S 1 n) atTop
      (nhds (coeff M S t / (S.card / (M:ℝ)))) := by
  have h1 : allowed M S 1 := ⟨by decide, by rwa [Nat.mod_eq_of_lt hM]⟩
  have hb := congr_limit hM hS hs 1
  rw [coeff_one] at hb
  have hr : 0 < S.card / (M:ℝ) := by
    have := card_pos.mpr (show S.Nonempty from ⟨1,hs⟩)
    positivity
  apply ((congr_limit hM hS hs t).div hb hr.ne').congr'
  filter_upwards with n
  exact div_div_div_cancel_right₀ (partSum_pos (pCount_valid h1) (base_pos _ _) n).ne' _ _

/-- Only the limiting ratio for length one is needed. -/
theorem eventual_bias {little : Bool} {u : ℝ}
    (hM : 1 < M) (hS : ∀ s ∈ S, s < M) (hs : 1 ∈ S)
    (data : Tendsto (fun n => gapHooks little 1 n / congrHooks M S 1 n) atTop
      (nhds (u / (S.card / (M:ℝ)))))
    (t : ℕ) (hu : u < coeff M S t) :
    ∀ᶠ n in atTop, gapHooks little t n < congrHooks M S t n := by
  have hr : 0 < S.card / (M:ℝ) := by
    have := card_pos.mpr (show S.Nonempty from ⟨1,hs⟩)
    positivity
  have hq := data.eventually_lt (congr_ratio hM hS hs t) ((div_lt_div_iff_of_pos_right hr).mpr hu)
  filter_upwards [hq] with n hn
  have hB : 0 ≤ congrHooks M S 1 n := by
    unfold congrHooks cells
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact (gap_le little t n).trans_lt (lt_of_not_ge fun h =>
    hn.not_ge (div_le_div_of_nonneg_right h hB))

end Hook
