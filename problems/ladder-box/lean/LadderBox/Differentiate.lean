import LadderBox.Holomorphic
import Mathlib.Analysis.Complex.RemovableSingularity

open MeasureTheory Filter Metric Set
open scoped Topology
noncomputable section

namespace LadderBox

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : ℂ → Ω → ℂ} {c : ℂ} {R : ℝ}

/-- A single majorant on the entire open disk. -/
structure DiskBounds (μ : Measure Ω) (F : ℂ → Ω → ℂ) (c : ℂ) (R : ℝ)
    (B : Ω → ℝ) : Prop where
  measurable : ∀ z, AEStronglyMeasurable (F z) μ
  entire : ∀ᵐ w ∂μ, Differentiable ℂ (fun z => F z w)
  integrable : Integrable B μ
  bound : ∀ᵐ w ∂μ, ∀ z ∈ ball c R, ‖F z w‖ ≤ B w

variable {B : Ω → ℝ}

/-- Cauchy's estimate preserves domination when we take derivatives,
provided we shrink the disk. The center can be moved as well. -/
theorem DiskBounds.shrink (h : DiskBounds μ F c R B)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : dist z c + 2*r ≤ R) :
    DiskBounds μ (fun u w => deriv (fun v => F v w) u) z r (fun w => B w / r) := by
  refine ⟨fun u => ?_, ?_, h.integrable.div_const r, ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
      (f := fun t w => t⁻¹ • (F (u + t) w - F u w))
      (fun t => ((h.measurable (u+t)).sub (h.measurable u)).const_smul t⁻¹)
      (h.entire.mono fun w hw => (hw u).hasDerivAt.tendsto_slope_zero)
  · exact h.entire.mono fun w hw u => (hw.analyticAt u).deriv.differentiableAt
  · exact (h.entire.and h.bound).mono fun w hw u hu =>
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hw.1.diffContOnCl
        fun v hv => hw.2 v (mem_ball.mpr (by
          have he : dist v u = r := mem_sphere.mp hv
          have he' : dist u z < r := mem_ball.mp hu
          linarith [dist_triangle v u c, dist_triangle u z c]))

/-- The derivative under the integral sign at any point in the disk. -/
theorem DiskBounds.first (h : DiskBounds μ F c R B) {z : ℂ} (hz : z ∈ ball c R) :
    Integrable (fun w => deriv (fun v => F v w) z) μ ∧
    HasDerivAt (fun v => ∫ w, F v w ∂μ) (∫ w, deriv (fun v => F v w) z ∂μ) z := by
  have hr : 0 < (R - dist z c) / 2 := half_pos (sub_pos.mpr (mem_ball.mp hz))
  have hf := h.shrink (z := z) hr (by linarith)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun u w => deriv (fun v => F v w) u) hr
    (Eventually.of_forall h.measurable)
    (h.integrable.mono' (h.measurable z) (h.bound.mono fun w hw => hw z hz))
    (hf.measurable z) hf.bound hf.integrable (h.entire.mono fun w hw u _ => (hw u).hasDerivAt)

/-- The equality for the first derivative holds on a neighborhood,
so it can itself be differentiated. -/
theorem DiskBounds.second (h : DiskBounds μ F c R B) (hR : 0 < R) :
    Integrable (fun w => deriv (deriv (fun v => F v w)) c) μ ∧
    HasDerivAt (deriv (fun v => ∫ w, F v w ∂μ))
      (∫ w, deriv (deriv (fun v => F v w)) c ∂μ) c := by
  have hf := h.shrink (z := c) (half_pos hR) (by rw [dist_self]; linarith)
  have hs := hf.first (mem_ball_self (half_pos hR))
  exact ⟨hs.1, hs.2.congr_of_eventuallyEq
    ((eventually_mem_set.mpr (ball_mem_nhds _ hR)).mono fun _ hz => (h.first hz).2.deriv)⟩

/-- First derivative under the integral sign, under the same assumptions as
`analytic_integral_disk`. No derivative majorant is required as input. -/
theorem deriv_integral_disk (hR : 0 < R) (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ w ∂μ, Differentiable ℂ (fun z => F z w))
    (hb : Integrable B μ) (hu : ∀ᵐ w ∂μ, ∀ z ∈ ball c R, ‖F z w‖ ≤ B w) :
    Integrable (fun w => deriv (fun v => F v w) c) μ ∧
    deriv (fun v => ∫ w, F v w ∂μ) c = ∫ w, deriv (fun v => F v w) c ∂μ := by
  have h := (DiskBounds.mk hm hd hb hu).first (mem_ball_self hR)
  exact ⟨h.1, h.2.deriv⟩

/-- Second derivative under the integral sign, with integrability. -/
theorem deriv2_integral_disk (hR : 0 < R) (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ w ∂μ, Differentiable ℂ (fun z => F z w))
    (hb : Integrable B μ) (hu : ∀ᵐ w ∂μ, ∀ z ∈ ball c R, ‖F z w‖ ≤ B w) :
    Integrable (fun w => deriv (deriv (fun v => F v w)) c) μ ∧
    deriv (deriv (fun v => ∫ w, F v w ∂μ)) c =
      ∫ w, deriv (deriv (fun v => F v w)) c ∂μ := by
  have h := (DiskBounds.mk hm hd hb hu).second hR
  exact ⟨h.1, h.2.deriv⟩

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- Integrand for a single face, before integration in the gap and weight variables. -/
def activeKernel (S : Finset ι) (W : ℂ → Ω → ℂ)
    (P : Ω → Fin n → Finset ι → ℝ) (q : ℂ) (w : Ω) : ℂ :=
  W q w * gapDelta (fun J =>
    Complex.exp (-2 * q * ((∑ i, Real.log (P w i J) : ℝ) : ℂ))) S

/-- The same estimate used for analyticity in Holomorphic.lean supplies
one majorant for the kernel. This is used for both differentiations. -/
theorem activeKernel_bounds {S : Finset ι} (hS : S.Nonempty)
    {W : ℂ → Ω → ℂ} (hm : ∀ q, Measurable (W q))
    (hd : ∀ w, Differentiable ℂ (fun q => W q w))
    {P : Ω → Fin n → Finset ι → ℝ} (hp : ∀ i J, Measurable fun w => P w i J)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) (he : η ≤ 1)
    {B : Ω → ℝ} (hb : Integrable B μ)
    (hc : ∀ᵐ w ∂μ, ∃ (y : ι → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ j ∈ S, 0 ≤ y j) ∧
      (∀ i, ∀ J ⊆ S, 1 ≤ P w i J ∧ P w i J ≤ 1 + K) ∧
      (∀ i, ∀ j ∈ S, ∀ J ⊆ S.erase j,
        P w i J ≤ P w i (insert j J) ∧ P w i (insert j J) ≤ P w i J + K * y j) ∧
      (∀ q : ℂ, ‖q‖ < R → ‖W q w‖ * (1+K) ^ (2 * n * ‖q‖ + η) *
        (∏ j ∈ S, y j ^ (η / S.card)) ≤ B w)) :
    DiskBounds μ (activeKernel S W P) 0 R
      (fun w => (2 ^ (S.card - 1) * (2 * n / η * R)) * B w) := by
  unfold activeKernel
  refine DiskBounds.mk (fun q => ?_) (Eventually.of_forall fun w => ?_)
    (hb.const_mul (2 ^ (S.card - 1) * (2 * n / η * R))) ?_
  · exact ((hm q).mul (Finset.measurable_sum S.powerset fun J _ =>
      measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ => (hp i J).log).complex_ofReal).cexp)).aestronglyMeasurable
  · exact (hd w).mul (Differentiable.fun_sum fun J _ =>
      (differentiable_const _).mul (((differentiable_const _).mul differentiable_id).mul
        (differentiable_const _)).cexp)
  · refine hc.mono fun w hw q hq => ?_
    obtain ⟨y, K, hK, hy, hP, hi, hu⟩ := hw
    have hqr : ‖q‖ < R := mem_ball_zero_iff.mp hq
    have hh := gapDelta_log_sum_le q hS hK hη he hy hP hi
    have hprod := Finset.prod_nonneg (s := S) (f := fun j => y j ^ (η / S.card))
      (fun j hj => Real.rpow_nonneg (hy j hj) _)
    have hw := hu q hqr
    have hBw : 0 ≤ B w := le_trans (by positivity) hw
    calc
      _ ≤ _ := (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
      _ = 2 ^ (S.card - 1) * (2 * n / η * ‖q‖) *
          (‖W q w‖ * (1+K) ^ (2 * n * ‖q‖ + η) * (∏ j ∈ S, y j ^ (η / S.card))) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqr.le
        (by positivity)) (by positivity)) hw (by positivity) (by positivity)

omit [DecidableEq ι] in
/-- The value and first two derivatives of the face integral are obtained
by integrating the corresponding terms of the kernel. -/
theorem activeIntegral_derivatives {S : Finset ι} {W : ℂ → Ω → ℂ}
    {P : Ω → Fin n → Finset ι → ℝ} (hR : 0 < R)
    (h : DiskBounds μ (activeKernel S W P) 0 R B) :
    let f := fun w q => activeKernel S W P q w
    Integrable (fun w => f w 0) μ ∧
    Integrable (fun w => deriv (f w) 0) μ ∧
    Integrable (fun w => deriv (deriv (f w)) 0) μ ∧
    deriv (activeIntegral μ S W P) 0 = (∫ w, deriv (f w) 0 ∂μ) ∧
    deriv (deriv (activeIntegral μ S W P)) 0 = (∫ w, deriv (deriv (f w)) 0 ∂μ) := by
  have h₁ := h.first (mem_ball_self hR)
  have h₂ := h.second hR
  exact ⟨h.integrable.mono' (h.measurable 0) (h.bound.mono fun w hw => hw 0 (mem_ball_self hR)),
    h₁.1, h₂.1, h₁.2.deriv, h₂.2.deriv⟩

/-- Relates the slope coefficient used by the singleton face expansion
to the ordinary second derivative under the integral sign. -/
theorem deriv_dslope_zero {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) :
    deriv (dslope f 0) 0 = deriv (deriv f) 0 / 2 := by
  have hs : AnalyticAt ℂ (dslope f 0) 0 := by
    have hn : {z | AnalyticAt ℂ f z} ∈ 𝓝 (0 : ℂ) := ha.eventually_analyticAt
    exact ((Complex.differentiableOn_dslope hn).mpr (fun _ hz =>
      (show AnalyticAt ℂ f _ from hz).differentiableAt.differentiableWithinAt)).analyticAt hn
  let g := dslope f 0
  have he : (fun z : ℂ => z * g z + f 0) = f := by
    funext z
    have hm : z * g z = f z - f 0 := by
      simpa only [g, sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z
    rw [hm, sub_add_cancel]
  have h₁ : deriv f =ᶠ[𝓝 (0:ℂ)] fun z => g z + z * deriv g z := by
    filter_upwards [hs.eventually_analyticAt] with z hz
    have hd := ((hasDerivAt_id' z).mul (show AnalyticAt ℂ g z from hz).differentiableAt.hasDerivAt).add_const (f 0)
    change HasDerivAt (fun x => x * g x + f 0) (1 * g z + z * deriv g z) z at hd
    rw [he, one_mul] at hd
    exact hd.deriv
  have hd := hs.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' (0:ℂ)).mul hs.deriv.differentiableAt.hasDerivAt)
  change HasDerivAt (fun z => g z + z * deriv g z)
    (deriv g 0 + (1 * deriv g 0 + 0 * deriv (deriv g) 0)) 0 at hd
  rw [h₁.deriv_eq, hd.deriv, one_mul, zero_mul, add_zero, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

end LadderBox
end
