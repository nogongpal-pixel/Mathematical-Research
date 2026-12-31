module

public import MirrorPeriods.SunsetExtra.Transfer

/-!
# A closed normalized disk with a sector removed
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Set Metric

/-- In the normalized source coordinate the enclosure has no dimension parameter. -/
def cap : Set ℂ := {z | ‖z‖ ≤ 1 + 99/100 * ‖z-1‖}

variable {n : ℕ} {z : ℂ} {t : ℝ}

private def joinTip (z : ℂ) (t : ℝ) : ℂ := z + t • (1-z)

theorem one_cap : (1:ℂ) ∈ cap := by
  simp [cap]

theorem cap_compact : IsCompact cap := by
  apply (isCompact_closedBall (1:ℂ) 200).of_isClosed_subset
  · exact isClosed_le (by fun_prop) (by fun_prop)
  intro z hz
  have h := norm_sub_le z (1:ℂ)
  rw [norm_one] at h
  rw [mem_closedBall,dist_eq_norm]
  change ‖z‖ ≤ 1+99/100*‖z-1‖ at hz
  linarith

theorem wedge_subset_cap {c : ℝ} (hc : c ≤ 99/100) : wedge c ⊆ cap := by
  intro z hz
  exact le_trans (le_of_lt hz) (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))

theorem cap_iff (hn : 4 ≤ n) : z ∈ cap ↔ threshold n * z ∈ shield n := by
  rw [cap,shield,Set.mem_ofPred_eq,Set.mem_ofPred_eq,mul_right_comm,threshold_mul hn]
  simp [← sub_eq_add_neg,norm_sub_rev]

private theorem joinTip_norm (ht : t ∈ Icc (0:ℝ) 1) :
    ‖joinTip z t - 1‖ = (1-t) * ‖z-1‖ := by
  have he : joinTip z t - 1 = (1-t) • (z-1) := by simp [joinTip,Complex.real_smul]; ring
  rw [he,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

private theorem joinTip_in (hz : z ∈ cap) (ht : t ∈ Icc (0:ℝ) 1) :
    joinTip z t ∈ cap := by
  have he : joinTip z t = (1-t) • z + t • (1:ℂ) := by simp [joinTip,Complex.real_smul]; ring
  change ‖joinTip z t‖ ≤ 1+99/100*‖joinTip z t-1‖
  rw [joinTip_norm ht,he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_one,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
  change ‖z‖ ≤ 1+99/100*‖z-1‖ at hz
  linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2)]

/-- Mean value estimate up to the corner, where no derivative is assumed. -/
theorem cap_mean_value {f f' : ℂ → ℂ} {C : ℝ} (hz : z ∈ cap)
    (hf : ContinuousOn f cap)
    (hd : ∀ u ∈ cap, u ≠ 1 → HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ cap, u ≠ 1 → ‖u-1‖ ≤ ‖z-1‖ → ‖f' u‖ ≤ C) :
    ‖f z - f 1‖ ≤ C * ‖z-1‖ := by
  by_cases h : z = 1
  · simp [h]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hc : ContinuousOn (f ∘ joinTip z) (Icc 0 1) :=
    hf.comp (by unfold joinTip; fun_prop) (fun _ ht => joinTip_in hz ht)
  have hn : ∀ t ∈ Ico (0:ℝ) 1, joinTip z t ≠ 1 := by
    intro t ht
    apply sub_ne_zero.mp
    rw [← norm_pos_iff,joinTip_norm (Ico_subset_Icc_self ht)]
    exact mul_pos (sub_pos.mpr ht.2) hp
  have ha : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt (f ∘ joinTip z)
      (f' (joinTip z t) * (1-z)) (Ici t) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    refine (hd _ (joinTip_in hz (Ico_subset_Icc_self ht)) (hn t ht)).comp t ?_
    simpa only [one_smul,id_eq] using! (((hasDerivAt_id t).smul_const (1-z)).const_add z)
  have hh : ∀ t ∈ Ico (0:ℝ) 1, ‖f' (joinTip z t) * (1-z)‖ ≤ C * ‖z-1‖ := by
    intro t ht
    rw [norm_mul,norm_sub_rev]
    refine mul_le_mul_of_nonneg_right (hb _ (joinTip_in hz (Ico_subset_Icc_self ht)) (hn t ht) ?_) (norm_nonneg _)
    rw [joinTip_norm (Ico_subset_Icc_self ht)]
    exact mul_le_of_le_one_left hp.le (sub_le_self _ ht.1)
  have hl := norm_image_sub_le_of_norm_deriv_right_le_segment hc ha hh 1 (right_mem_Icc.mpr zero_le_one)
  simpa [joinTip,norm_sub_rev] using hl

theorem cap_linearization {f f' : ℂ → ℂ}
    (hf : ContinuousOn f cap) (hf' : ContinuousOn f' cap)
    (hd : ∀ u ∈ cap, u ≠ 1 → HasDerivAt f (f' u) u)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[cap] (1:ℂ), ‖f z - f 1 - f' 1 * (z-1)‖ ≤ ε * ‖z-1‖ := by
  let g := fun z => f z - f' 1 * z
  let g' := fun z => f' z - f' 1
  have hg : ContinuousOn g cap := hf.sub (continuousOn_const.mul continuousOn_id)
  have hdg : ∀ u ∈ cap, u ≠ 1 → HasDerivAt g (g' u) u := by
    intro u hu hne
    simpa only [mul_one,id_eq] using! (hd u hu hne).sub ((hasDerivAt_id u).const_mul (f' 1))
  obtain ⟨δ,hδ,hs⟩ := Metric.continuousWithinAt_iff.mp (hf' 1 one_cap) ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1:ℂ) hδ)] with z hz hz'
  rw [show f z - f 1 - f' 1 * (z-1) = g z - g 1 by unfold g; ring]
  apply cap_mean_value (f' := g') hz hg hdg
  intro u hu _ h
  rw [mem_ball,dist_eq_norm] at hz'
  exact le_of_lt (by simpa [dist_eq_norm,g'] using hs hu (show dist u 1 < δ by rw [dist_eq_norm]; exact h.trans_lt hz'))

end MirrorPeriods.Sunset
