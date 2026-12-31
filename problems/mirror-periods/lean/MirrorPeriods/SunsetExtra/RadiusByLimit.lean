module

public import MirrorPeriods.SunsetExtra.LocalTransfer

/-!
# A nonzero power-law limit forces singularity at the corner
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Metric Asymptotics
variable {n a : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ}
  {v z C : ℂ} {c p : ℝ} {f g : ℂ → ℂ}

theorem wedge_identity (hc : 0 < c) (hc' : c < 1)
    (hf : AnalyticOnNhd ℂ f (wedge c)) (hg : AnalyticAt ℂ g 1)
    (he : f =ᶠ[𝓝[ball 0 1] (1:ℂ)] g) :
    f =ᶠ[𝓝[wedge c] 1] g := by
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
  obtain ⟨a,_,ha⟩ := wedge_star_near hc hc' hδ
  have h₁ : (1:ℂ) ∈ closure (ball 0 1) := by simp [closure_ball (0:ℂ) one_ne_zero]
  obtain ⟨b,hb,hb'⟩ := Metric.mem_closure_iff.mp h₁ δ hδ
  have hb₁ : b ∈ ball (1:ℂ) δ := by rwa [mem_ball,dist_comm]
  let U := wedge c ∩ ball 1 δ
  have hbU : b ∈ U := ⟨closedExceptOne_subset hc (ball_subset_closedExceptOne hb),hb₁⟩
  have haU : a ∈ U := ha.segment_subset hbU (left_mem_segment ℝ _ _)
  have hU : IsPreconnected U := (ha.isPathConnected haU).isConnected.isPreconnected
  have hgb : AnalyticOnNhd ℂ g U := fun _ h => (hs h.2).1
  have heb : f =ᶠ[𝓝 b] g := by
    filter_upwards [isOpen_ball.mem_nhds hb,isOpen_ball.mem_nhds hb₁] with z hz hz'
    exact (hs hz').2 hz
  have h := (hf.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq hgb hU hbU heb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)] with z hz hz'
  exact h ⟨hz,hz'⟩

theorem superpolynomial_decay (hc : 0 < c) (hc' : c < 1)
    (hf : AnalyticOnNhd ℂ f (wedge c)) (he : ExtendsAcross f 1 1) (hp : 0 ≤ p) :
    CoeffLimit f (p+1) 0 := by
  obtain ⟨g,hg,h⟩ := he
  have he' := wedge_identity hc hc' hf hg h.symm
  apply transfer_remainder hc hc'.le hp hf hg
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [he'] with z hz
  rw [Pi.sub_apply,hz,sub_self,norm_zero]
  positivity

theorem CoeffLimit.no_extension (h : CoeffLimit f (p+1) C) (hc : 0 < c) (hc' : c < 1)
    (hf : AnalyticOnNhd ℂ f (wedge c)) (hp : 0 ≤ p) (hC : C ≠ 0) :
    ¬ ExtendsAcross f 1 1 := by
  intro he
  exact hC (tendsto_nhds_unique h (superpolynomial_decay hc hc' hf he hp))

theorem diagonal_extension_normal {A : ℕ → ℂ → ℂ} {n a : ℕ}
    (h : ExtendsAcross (diagonalDescendant n A a) (rho n) (imageTip n)) :
    ExtendsAcross (normalizedLocal n A (a+2)) 1 1 := by
  obtain ⟨g,hg,he⟩ := h
  have hf : AnalyticAt ℂ (fun v => imageTip n * v) 1 := analyticAt_const.mul analyticAt_id
  have ht : Tendsto (fun v => imageTip n * v) (𝓝[ball 0 1] 1) (𝓝[ball 0 (rho n)] (imageTip n)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_one] using hf.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ball (0:ℂ) 1))
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_ball,dist_zero_right,norm_mul,imageTip_norm]
    exact mul_lt_of_lt_one_right (rho_pos _) hz
  refine ⟨fun v => g (imageTip n * v) / -(descScale n a:ℂ),
    (hg.comp_of_eq hf (mul_one _)).div_const,?_⟩
  filter_upwards [ht.eventually he] with v hv
  have hne : -(descScale n a:ℂ) ≠ 0 := neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (descScale_pos n a).ne')
  rw [hv,diagonalDescendant,mul_div_cancel_left₀ _ (imageTip_ne _),mul_div_cancel_left₀ _ hne]

theorem AmbientLaw.diagonal_ball (h : AmbientLaw n B A L) (hn : 4 ≤ n) (ha : a ≤ n-2) :
    AnalyticOnNhd ℂ (diagonalDescendant n A a) (ball 0 (rho n)) := by
  exact fun _ hz => h.diagonal_analytic hn ha _ (regular_of_norm (by simpa [mem_ball] using hz))

theorem AmbientLaw.diagonal_radius_of_singular (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    (ha : a ≤ n-2) (he : ¬ ExtendsAcross (normalizedLocal n A (a+2)) 1 1) :
    (taylorSeries (diagonalDescendant n A a)).radius = ENNReal.ofReal (rho n) := by
  exact taylorSeries_radius (rho_pos n) (h.diagonal_ball hn ha) (imageTip_norm n)
    (fun h' => he (diagonal_extension_normal h'))

theorem AmbientLaw.diagonal_singular_iff (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    (ha : a ≤ n-2) (he : ¬ ExtendsAcross (normalizedLocal n A (a+2)) 1 1) (hz : ‖z‖ = rho n) :
    ¬ ExtendsAcross (diagonalDescendant n A a) (rho n) z ↔ z = -(rho n:ℂ) := by
  constructor
  · intro h' ; by_contra hz'; exact h' ⟨_,h.diagonal_analytic hn ha z ⟨hz.le,hz'⟩,EventuallyEq.rfl⟩
  rintro rfl h'; exact he (diagonal_extension_normal h')

theorem AmbientLaw.nonzero_singular (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    (ha : a ≤ n-2) (hd : descConstant n A L (a+1) ≠ 0) :
    ¬ ExtendsAcross (normalizedLocal n A (a+2)) 1 1 := by
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  exact (h.local_coeffLimit hn ha).no_extension hr.pos (by linarith only [hr.small])
    (h.normalized_analytic hn hr (by omega)) (zero_le_one.trans (alpha_gt hn).le)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (inverseConstant_pos hn).ne') hd)

end MirrorPeriods.Sunset
