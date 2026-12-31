module

public import MirrorPeriods.SunsetExtra.DerivativeDecay

/-!
# Bounds on growing circles for the coefficients of a derivative
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Metric Set

variable {q ε : ℝ} {m : ℕ} {f : ℂ → ℂ}

private def rad (m : ℕ) : ℝ := m / ((m:ℝ) + 1)

private theorem rad_pos (hm : 0 < m) : 0 < rad m := by
  unfold rad
  positivity

private theorem rad_lt (m : ℕ) : rad m < 1 := by
  unfold rad
  exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ zero_lt_one)

private theorem rad_sub (m : ℕ) : 1 - rad m = ((m:ℝ) + 1)⁻¹ := by
  unfold rad
  field_simp
  ring

private theorem inv_rad_pow (hm : 0 < m) : ((rad m)^m)⁻¹ ≤ exp 1 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : (rad m)⁻¹ = (m:ℝ)⁻¹ + 1 := by unfold rad; field_simp; ring
  rw [← inv_pow,h₁,show exp 1 = exp ((m:ℝ)*(m:ℝ)⁻¹) by rw [mul_inv_cancel₀ hm'.ne'],
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _

private theorem inv_one_rad (hm : 0 < m) : (1 - (rad m)^2)⁻¹ ≤ m + (1:ℝ) := by
  have h₁ : rad m ^ 2 ≤ rad m := by rw [pow_two]; exact mul_le_of_le_one_right (rad_pos hm).le (rad_lt m).le
  have h₂ : 0 < 1-rad m := sub_pos.mpr (rad_lt m)
  apply (one_div_le_one_div_of_le h₂ (sub_le_sub_left h₁ 1) |>.trans_eq ?_).trans_eq' (one_div _)
  rw [rad_sub,one_div,inv_inv]

private theorem near_tip (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = rad m)
    (h : ‖f z‖ * ‖z-1‖^(q+2) ≤ ε) : ‖f z‖ * ‖z-1‖^2 ≤ ε * (m+(1:ℝ))^q := by
  have h₁ := norm_sub_norm_le (1:ℂ) z
  rw [norm_sub_rev,norm_one,hz,rad_sub] at h₁
  have h₂ := rpow_le_rpow (by positivity) h₁ hq.le
  have h₃ : 0 < ‖z-1‖ := lt_of_lt_of_le (by positivity) h₁
  rw [Real.inv_rpow (by positivity)] at h₂
  rw [Real.rpow_add h₃,Real.rpow_two] at h
  rw [← div_le_iff₀ (by positivity),div_eq_mul_inv,mul_assoc,mul_comm (‖z-1‖^2)]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)) (norm_nonneg _)) h

private theorem uniform_circle (hq : 0 < q) (hf : AnalyticOnNhd ℂ f closedExceptOne)
    (hd : Decays f (q+2)) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z, ‖z‖ = rad m → ‖f z‖ * ‖z-1‖^2 ≤ ε * (m+(1:ℝ))^q := by
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hd ε hε))
  let K := closedBall (0:ℂ) 1 \ ball 1 δ
  have hK : K ⊆ closedExceptOne := by
    intro z hz
    exact ⟨by simpa [mem_closedBall] using hz.1,fun h => hz.2 (h.symm ▸ mem_ball_self hδ)⟩
  have hC : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hc : ContinuousOn (fun z => ‖f z‖ * ‖z-1‖^2) K := (hf.continuousOn.mono hK).norm.mul (by fun_prop)
  obtain ⟨C,hB⟩ := hC.exists_bound_of_continuousOn hc
  have ht : Tendsto (fun m : ℕ => ε * (m+(1:ℝ))^q) atTop atTop :=
    ((tendsto_rpow_atTop hq).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hε
  filter_upwards [ht.eventually (eventually_ge_atTop C)] with m hm
  intro z hz
  have hz' : z ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,hz]; exact rad_lt _
  by_cases h : z ∈ ball (1:ℂ) δ
  · exact near_tip hq hz (hs h (ball_subset_closedExceptOne hz'))
  exact ((le_abs_self _).trans (hB _ ⟨ball_subset_closedBall hz',h⟩)).trans hm

theorem cauchy_decay (hq : 0 < q) (hf : AnalyticOnNhd ℂ f closedExceptOne)
    (hd : Decays f (q+2)) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ‖taylorCoeff f m‖ ≤ ε * (m+(1:ℝ))^(q+1) := by
  have hδ : 0 < ε / exp 1 := by positivity
  filter_upwards [uniform_circle hq hf hd hδ,eventually_gt_atTop 0] with m h hm
  have hm' := rad_pos hm
  have hc : closedBall (0:ℂ) (rad m) ⊆ closedExceptOne :=
    Subset.trans (closedBall_subset_ball (rad_lt m)) ball_subset_closedExceptOne
  have hd' : DiffContOnCl ℂ f (ball 0 (rad m)) := by
    refine ⟨hf.differentiableOn.mono (Subset.trans ball_subset_closedBall hc),?_⟩
    rw [closure_ball _ hm'.ne']
    exact hf.continuousOn.mono hc
  apply (weighted_Cauchy hm' (rad_lt m) hd' h m).trans
  rw [div_eq_mul_inv _ ((rad m)^m),div_eq_mul_inv _ (1-(rad m)^2)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (inv_one_rad hm) (by positivity)) (inv_rad_pow hm) (by positivity) (by positivity))
  rw [Real.rpow_add_one (by positivity)]
  exact le_of_eq (by field_simp)

end MirrorPeriods.Sunset
