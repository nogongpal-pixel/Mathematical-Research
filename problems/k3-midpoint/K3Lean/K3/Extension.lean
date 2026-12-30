import K3.Bending
import K3.FirstRow

/-! A lower bound on the actual conjugate extension. Two test points are
off-grid, so this does not imply the prescribed one-point estimate. -/
open Filter Set Posture
open scoped Topology
noncomputable section
namespace K3.Edge
open Convergence

def err (r : ℕ) (u : ℝ) :=
  V (degree (sample r)) (Chart.bary u 0) - limitPotential (Chart.bary u 0)

theorem err_zero (r : ℕ) : err r 0 = atMid (sample r) - limitWeight := by
  have he : Chart.bary 0 0 = midPoint := by norm_num [Chart.bary,midPoint]
  rw [err,he,atMid_eq,identify]

/-- A signed second difference of the extension error. -/
def contrast (r : ℕ) := (err r 0 + err r (h r))/2 - err r (h r / 2)

theorem exact_contrast (r : ℕ) :
    contrast r = bend (h r / 2) - bend (h r)/2 := by
  obtain ⟨L,hL⟩ := FirstRow.affine r
  have hp := h_pos r
  rw [contrast,err_zero,err,err,bend,bend,
    hL _ (show h r ∈ Icc (0:ℝ) (h r) from ⟨hp.le,le_rfl⟩),
    hL _ (show h r / 2 ∈ Icc (0:ℝ) (h r) from ⟨by linarith,by linarith⟩)]
  ring

theorem contrast_limit :
    Tendsto (fun r => factor r * contrast r) atTop (𝓝 (-(1/(2*Real.pi)))) := by
  have ht := half_limit.sub (sample_limit.div_const 2)
  rw [show 1/(2*Real.pi) - (2/Real.pi)/2 = -(1/(2*Real.pi)) by ring] at ht
  apply ht.congr
  intro r
  rw [exact_contrast]
  ring

def maxErr (r : ℕ) := max |err r 0| (max |err r (h r / 2)| |err r (h r)|)

theorem max_bound (r : ℕ) : -contrast r ≤ 2 * maxErr r := by
  have h₀ : -err r 0 ≤ maxErr r :=
    (neg_le_abs _).trans (le_max_left _ _)
  have hm : err r (h r / 2) ≤ maxErr r :=
    (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₁ : -err r (h r) ≤ maxErr r :=
    (neg_le_abs _).trans ((le_max_right _ _).trans (le_max_right _ _))
  unfold contrast
  linarith only [h₀,hm,h₁]

theorem log_lower {c : ℝ} (hc : c < 1/(4*Real.pi)) :
    ∀ᶠ r in atTop, c < factor r * maxErr r := by
  have hlt : -(1/(2*Real.pi)) < -(2*c) := by
    rw [show 1/(2*Real.pi) = 2*(1/(4*Real.pi)) by ring]
    linarith only [hc]
  filter_upwards [contrast_limit.eventually (gt_mem_nhds hlt)] with r hr
  linarith only [hr,mul_le_mul_of_nonneg_left (max_bound r) (factor_pos r).le]

theorem boundary_lower {c : ℝ} (hc : c < 1/(4*Real.pi)) :
    ∀ᶠ r in atTop, ∃ x : Boundary,
      c * Real.log (sampleScale r) / sampleScale r ^ 2 <
        |V (degree (sample r)) x - limitPotential x| := by
  filter_upwards [log_lower hc, h_limit.eventually good_eventually] with r hr hg
  have hs : 1 < sampleScale r := by
    unfold sampleScale
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r)]
  have hl := Real.log_pos hs
  have hp := zero_lt_one.trans hs
  have he : c * Real.log (sampleScale r) / sampleScale r ^ 2 < maxErr r := by
    rw [factor,div_mul_eq_mul_div,lt_div_iff₀ hl] at hr
    rw [div_lt_iff₀ (by positivity)]
    simpa only [mul_comm (sampleScale r ^ 2)] using hr
  have aux (u : ℝ) (hu : u ∈ Partial.I)
      (hb : c * Real.log (sampleScale r) / sampleScale r^2 < |err r u|) :
      c * Real.log (sampleScale r) / sampleScale r^2 <
        |V (degree (sample r)) (Chart.x u 0) - limitPotential (Chart.x u 0)| := by
    rw [Chart.x_eq (show Chart.good u 0 from ⟨hu,Partial.J_zero⟩)]
    exact hb
  rcases lt_max_iff.mp he with h₀|h'
  · exact ⟨_,aux _ Partial.I_zero h₀⟩
  rcases lt_max_iff.mp h' with hm|h₁
  · exact ⟨_,aux _ ⟨(half_pos (h_pos r)).le,(half_lt_self (h_pos r)).le.trans hg.2⟩ hm⟩
  exact ⟨_,aux _ hg h₁⟩

theorem max_divergence :
    Tendsto (fun r => sampleScale r ^ 2 * maxErr r) atTop atTop := by
  have hc : 0 < 1/(8*Real.pi) := by positivity
  have hl := (Real.tendsto_log_atTop.comp sampleScale_tendsto).const_mul_atTop hc
  apply tendsto_atTop_mono' atTop _ hl
  filter_upwards [log_lower (show 1/(8*Real.pi) < 1/(4*Real.pi) from
    one_div_lt_one_div_of_lt (by positivity) (by linarith only [Real.pi_pos])),
    sampleScale_tendsto.eventually (eventually_gt_atTop 1)] with r hr hp
  rw [factor,div_mul_eq_mul_div,lt_div_iff₀ (Real.log_pos hp)] at hr
  exact hr.le

/-- A separate condition on the height of the affine piece. Its curvature
is determined above without this condition. -/
theorem problem_iff_height : ProblemOne ↔
    Tendsto (fun r => factor r * ((err r 0 - err r (h r))/2 + err r (h r/2)))
      atTop (𝓝 0) := by
  have eq (r : ℕ) : sampledRate limitWeight r - factor r * contrast r =
      factor r * ((err r 0 - err r (h r))/2 + err r (h r/2)) := by
    rw [sampledRate, contrast,err_zero,factor]
    ring
  constructor
  · intro H
    have ht : Tendsto (sampledRate limitWeight) atTop (𝓝 (-(1/(2*Real.pi)))) := H.2.1
    have hh := ht.sub contrast_limit
    rw [sub_self] at hh
    exact hh.congr eq
  intro H
  refine ⟨midpoint_convergence,?_,lead_neg⟩
  have hh := H.add contrast_limit
  rw [zero_add] at hh
  change Tendsto (sampledRate limitWeight) atTop _
  exact hh.congr (fun r => by rw [← eq,sub_add_cancel])

end K3.Edge
