module

public import MirrorPeriods.SunsetExtra.Wedge

/-!
# Derivatives of a remainder on a sector
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Metric Asymptotics

variable {c p : ℝ} {f P : ℂ → ℂ}

/-- The bound relevant to a derivative of order strictly greater than the
singularity exponent. -/
def Decays (f : ℂ → ℂ) (p : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[closedExceptOne] (1:ℂ), ‖f z‖ * ‖z-1‖^p ≤ ε

theorem analytic_iterated {z : ℂ} (ha : AnalyticAt ℂ f z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem analytic_decays (ha : AnalyticAt ℂ f 1) (hp : 0 < p) : Decays f p := by
  intro ε hε
  have h : Tendsto (fun z : ℂ => ‖z-1‖^p) (𝓝 1) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ => ‖z-1‖) (𝓝 1) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (1:ℂ)) (𝓝 1)).sub (tendsto_const_nhds (x := (1:ℂ)))).norm
    simpa only [zero_rpow hp.ne'] using ht.rpow_const (Or.inr hp.le)
  have ht := ha.continuousAt.tendsto.norm.mul h
  rw [mul_zero] at ht
  exact eventually_nhdsWithin_of_eventually_nhds ((ht.eventually (gt_mem_nhds hε)).mono
    (fun _ h => le_of_lt h))

private theorem collar_decay (hc : 0 < c) (hc' : c ≤ 1) (hp : 0 ≤ p)
    (ha : ∀ᶠ z in 𝓝[wedge c] (1:ℂ), AnalyticAt ℂ f z)
    (hs : f =o[𝓝[wedge c] (1:ℂ)] (fun z => ‖z-1‖^p)) (k : ℕ) :
    Decays (iteratedDeriv k f) ((k:ℝ) - p) := by
  intro ε hε
  let b := c/4
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := by unfold b; linarith
  let δ := ε * b^k / ((k.factorial:ℝ) * 2^p)
  have hδ : 0 < δ := by unfold δ; positivity
  have hw := eventually_collar hb' (eventually_nhdsWithin_iff.mp (ha.and (hs.def hδ)))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hw] with z hz hu
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have hball : ∀ u ∈ closedBall z (b*‖z-1‖), AnalyticAt ℂ f u ∧
      ‖f u‖ ≤ δ * ‖‖u-1‖^p‖ := fun u h => hu u h (wedge_collar hc hc' hz h)
  have hf : DiffContOnCl ℂ f (ball z (b*‖z-1‖)) := by
    apply DifferentiableOn.diffContOnCl
    exact fun u h => (hball u (closure_ball_subset_closedBall h)).1.differentiableAt.differentiableWithinAt
  have hbd : ∀ u ∈ sphere z (b*‖z-1‖), ‖f u‖ ≤ δ * (2*‖z-1‖)^p := by
    intro u h
    apply (hball u (sphere_subset_closedBall h)).2.trans
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (norm_nonneg _) (collar_upper hb' (sphere_subset_closedBall h)) hp) hδ.le
  have h₁ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (mul_pos hb hd) hf hbd
  apply (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ‖z-1‖^((k:ℝ)-p) by positivity)).trans
  rw [Real.rpow_sub hd,Real.rpow_natCast,Real.mul_rpow (by norm_num) hd.le,mul_pow]
  unfold δ
  exact le_of_eq (by field_simp)

theorem derivative_decay (hc : 0 < c) (hc' : c ≤ 1) (hp : 0 ≤ p)
    (hf : AnalyticOnNhd ℂ f (wedge c)) (hP : AnalyticAt ℂ P 1)
    (hs : (f - P) =o[𝓝[wedge c] (1:ℂ)] (fun z => ‖z-1‖^p)) {k : ℕ} (hk : p < k) :
    Decays (iteratedDeriv k f) ((k:ℝ) - p) := by
  have ha : ∀ᶠ z in 𝓝[wedge c] (1:ℂ), AnalyticAt ℂ (f-P) z := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds hP.eventually_analyticAt] with z hz ha
    exact (hf z hz).sub ha
  have h₁ := collar_decay hc hc' hp ha hs k
  have h₂ := analytic_decays (analytic_iterated hP k) (sub_pos.mpr hk)
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,h₁ _ (half_pos hε),h₂ _ (half_pos hε),
    eventually_nhdsWithin_of_eventually_nhds hP.eventually_analyticAt] with z hz h₁' h₂' hP'
  have hf' := hf z (closedExceptOne_subset hc hz)
  rw [iteratedDeriv_sub hf'.contDiffAt hP'.contDiffAt] at h₁'
  have hh := norm_le_norm_add_norm_sub (iteratedDeriv k P z) (iteratedDeriv k f z)
  rw [norm_sub_rev] at hh
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ ‖z-1‖^((k:ℝ)-p) by positivity)).trans
  linarith

end MirrorPeriods.Sunset
