import K3.Corner

/-! The normal logarithm in the original, full-cost potential. -/
open Filter Set
open scoped Topology
noncomputable section
namespace K3.Edge
open Convergence Partial

def bend (u : ℝ) := limitPotential (Chart.bary u 0) - limitWeight + u

theorem identity {u : ℝ} (hu : u ∈ I) :
    bend u = 2 * (W u 0 - W 0 0) := by
  have he := axis_identity hu
  rw [Chart.x_eq (show Chart.good u 0 from ⟨hu,J_zero⟩)] at he
  rw [bend, W_origin]
  linarith only [he]

theorem good_eventually : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ I := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with u hu
  exact Ioo_subset_Icc_self hu

theorem expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      |bend u + (2/Real.pi)*u^2*Real.log u| ≤ C*u^2 := by
  obtain ⟨B,hB,h⟩ := normal_log_bound
  refine ⟨2*B, by positivity, ?_⟩
  filter_upwards [good_eventually,h] with u hu he
  rw [identity hu,abs_le,show 2/Real.pi = 2*(1/Real.pi) by ring]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

theorem normal_limit :
    Tendsto (fun u => bend u / (u^2*Real.log u)) (𝓝[>] 0) (𝓝 (-(2/Real.pi))) := by
  have ht := (tendsto_const_nhds (x := (2:ℝ))).mul normal_log_limit
  rw [show 2 * -(1/Real.pi) = -(2/Real.pi) by ring] at ht
  apply ht.congr'
  filter_upwards [good_eventually] with u hu
  rw [identity hu, mul_div_assoc]

def h (r : ℕ) := mesh (sample r)
def factor (r : ℕ) := sampleScale r ^ 2 / Real.log (sampleScale r)

theorem h_eq (r : ℕ) : h r = (sampleScale r)⁻¹ := by
  rw [h, mesh, scale_sample, sampleScale]

theorem h_pos (r : ℕ) : 0 < h r := inv_pos.mpr (scale_pos _)

theorem factor_pos (r : ℕ) : 0 < factor r := by
  have hp : 1 < sampleScale r := by
    unfold sampleScale
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r)]
  exact div_pos (pow_pos (zero_lt_one.trans hp) 2) (Real.log_pos hp)

theorem h_limit : Tendsto h atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨(scale_tendsto.comp sample_tendsto).inv_tendsto_atTop,Eventually.of_forall h_pos⟩

theorem sample_limit :
    Tendsto (fun r => factor r * bend (h r)) atTop (𝓝 (2/Real.pi)) := by
  have ht := (normal_limit.comp h_limit).neg
  rw [neg_neg] at ht
  apply ht.congr
  intro r
  simp only [Function.comp_apply,h_eq,Real.log_inv, factor, inv_pow, div_eq_mul_inv, mul_inv, inv_neg, inv_inv]
  ring

theorem half_limit :
    Tendsto (fun r => factor r * bend (h r/2)) atTop (𝓝 (1/(2*Real.pi))) := by
  have hx : Tendsto (fun r => h r / 2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht := (tendsto_nhdsWithin_iff.mp h_limit).1.div_const (2:ℝ)
    rw [zero_div] at ht
    exact ⟨ht,Eventually.of_forall (fun r => half_pos (h_pos r))⟩
  have hL := (Real.tendsto_log_atTop.comp sampleScale_tendsto)
  have hc := (tendsto_const_nhds (x := (-1:ℝ))).sub
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop hL)
  have ht := ((normal_limit.comp hx).mul hc).div_const (4:ℝ)
  rw [show -(2/Real.pi) * (-1-0) / 4 = 1/(2*Real.pi) by ring] at ht
  apply ht.congr'
  filter_upwards [sampleScale_tendsto.eventually (eventually_gt_atTop 1)] with r hr
  have h0 : 0 < sampleScale r := zero_lt_one.trans hr
  have hl := Real.log_pos hr
  have hl' : 0 < Real.log (sampleScale r) + Real.log 2 :=
    add_pos hl (Real.log_pos (by norm_num))
  simp only [Function.comp_apply,h_eq,Real.log_div (inv_ne_zero h0.ne') (by norm_num : (2:ℝ) ≠ 0),
    Real.log_inv,factor]
  rw [show -Real.log (sampleScale r) - Real.log 2 =
    -(Real.log (sampleScale r) + Real.log 2) by ring]
  field_simp
  ring

end K3.Edge
