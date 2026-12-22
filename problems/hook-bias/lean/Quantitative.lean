import MainResult

noncomputable section
namespace Hook
open Filter

theorem hook_limsup {M : ℕ} {S : Finset ℕ} {little : Bool} {u : ℝ}
    (hM : 1 < M) (hS : ∀ s ∈ S, s < M) (hs : 1 ∈ S)
    (data : Tendsto (fun n => gapHooks little 1 n / congrHooks M S 1 n) atTop
      (nhds (u / (S.card / (M:ℝ)))))
    (t : ℕ) (hc : 0 < coeff M S t) :
    limsup (fun n => gapHooks little t n / congrHooks M S t n) atTop ≤ u / coeff M S t := by
  have hr : 0 < S.card / (M:ℝ) := by
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨1,hs⟩)
    positivity
  have hlim := data.div (congr_ratio hM hS hs t) (div_pos hc hr).ne'
  rw [div_div_div_cancel_right₀ hr.ne'] at hlim
  have hb := congr_limit hM hS hs 1
  rw [coeff_one] at hb
  have h1 : allowed M S 1 := ⟨by decide, by rwa [Nat.mod_eq_of_lt hM]⟩
  have htop : Tendsto (fun n => gapHooks little 1 n / congrHooks M S t n) atTop
      (nhds (u / coeff M S t)) := by
    apply hlim.congr'
    filter_upwards [hb.eventually (lt_mem_nhds hr)] with n hn
    have hB := (div_pos_iff_of_pos_right
      (partSum_pos (pCount_valid h1) (base_pos _ _) n)).mp hn
    exact div_div_div_cancel_right₀ hB.ne' _ _
  have hnn : ∀ n, 0 ≤ congrHooks M S t n := by
    intro n
    unfold congrHooks cells
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine le_trans ?_ htop.limsup_eq.le
  refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_le _ (x:=0) ?_) htop.isBoundedUnder_le
  · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (gap_le little t n) (hnn n)
  · intro n
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (hnn n)

theorem rr_limsup (data : RR_one) (t : ℕ) (ht : 3 ≤ t) :
    limsup (fun n => gapHooks false t n / congrHooks 5 {1,4} t n) atTop
      ≤ 2 * Real.log ((1+Real.sqrt 5)/2) ∧ 2 * Real.log ((1+Real.sqrt 5)/2) < 1 := by
  have hlog : 0 ≤ Real.log ((1+Real.sqrt 5)/2) :=
    Real.log_nonneg (by linarith [Real.one_le_sqrt.mpr (show (1:ℝ) ≤ 5 by norm_num)])
  have hc := coeff_five t ht
  refine ⟨?_,by linarith [log_five]⟩
  calc
    _ ≤ Real.log ((1+Real.sqrt 5)/2) / coeff 5 {1,4} t := by
      refine hook_limsup (by decide) (by simp) (by decide) ?_ t (by linarith)
      norm_num [RR_one] at data ⊢
      exact data
    _ ≤ _ := by
      apply (div_le_div_of_nonneg_left hlog (by norm_num) hc).trans
      apply le_of_eq
      ring

theorem lg_limsup (data : LG_one) (t : ℕ) (ht : 3 ≤ t) :
    limsup (fun n => gapHooks true t n / congrHooks 8 {1,5,6} t n) atTop
      ≤ 19/18 * Real.log (1+Real.sqrt 2) ∧ 19/18 * Real.log (1+Real.sqrt 2) < 1 := by
  have hlog : 0 ≤ Real.log (1+Real.sqrt 2)/2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.sqrt_nonneg 2])) (by norm_num)
  have hc := coeff_eight t ht
  refine ⟨?_,by linarith [log_eight]⟩
  calc
    _ ≤ (Real.log (1+Real.sqrt 2)/2) / coeff 8 {1,5,6} t := by
      refine hook_limsup (by decide) (by simp) (by decide) ?_ t (by linarith)
      norm_num [LG_one] at data ⊢
      exact data
    _ ≤ _ := by
      apply (div_le_div_of_nonneg_left hlog (by norm_num) hc).trans
      apply le_of_eq
      ring

end Hook
