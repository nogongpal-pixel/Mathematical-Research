module

public import MirrorPeriods.SunsetExtra.NormalBound

/-!
# The inverse germ continues through an enlarged disk
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Set Metric

variable {n : ℕ} {c : ℝ} {z v y : ℂ}

private def extendedTarget (n : ℕ) (c : ℝ) :=
  (fun v => imageTip n * v) '' wedge c

theorem normalized_shield_interior (hn : 4 ≤ n) (hz : z ∈ wedge (99/100)) :
    threshold n * z ∈ interior (shield n) := by
  have h : {y | y / threshold n ∈ wedge (99/100)} ⊆ shield n := by
    intro y hy
    have hh := (cap_iff hn).mp (wedge_subset_cap (le_refl _) hy)
    rwa [mul_div_cancel₀ _ (threshold_ne hn)] at hh
  apply interior_mono h
  have ho : IsOpen {y | y / threshold n ∈ wedge (99/100)} :=
    (wedge_open _).preimage (continuous_id.div_const _)
  rw [ho.interior_eq,Set.mem_ofPred_eq,mul_div_cancel_left₀ _ (threshold_ne hn)]
  exact hz

private theorem shield_regular_extended (hn : 4 ≤ n) (hr : WedgeRegular n c)
    (hy : y ∈ shield n) (hm : mirror n y ∈ extendedTarget n c) :
    y ∈ slit n ∧ y ∈ interior (shield n) := by
  let z := y / threshold n
  have he : threshold n * z = y := mul_div_cancel₀ _ (threshold_ne hn)
  have hz : z ∈ cap := (cap_iff hn).mpr (he.symm ▸ hy)
  have hv : normal n z ∈ wedge c := by
    obtain ⟨v,hv,h⟩ := hm
    rwa [normal,he,← h,mul_div_cancel_left₀ _ (imageTip_ne n)]
  have h := hr.inside z hz hv
  have hne : z ≠ 1 := fun h' => one_off_wedge _ (h' ▸ h)
  rw [← he]
  exact ⟨threshold_slit hn hz hne,normalized_shield_interior hn h⟩

theorem extended_fiber (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    SingleFiber (mirror n) (shield n) (imageTip n * v) := by
  have hV : IsPreconnected (extendedTarget n c) :=
    (wedge_preconnected hr.pos (by linarith only [hr.small])).image _ (by fun_prop)
  have h₀ := mirror_fiber hn (regular_of_norm (show ‖(0:ℂ)‖ < rho n by simpa using rho_pos n))
  refine h₀.propagate (V := extendedTarget n c) ⟨0,zero_wedge hr.pos,mul_zero _⟩ hV (shield_compact hn)
    (mirror_continuousOn hn) ?_ ⟨v,hv,rfl⟩
  intro y hy hm
  obtain ⟨hs,hi⟩ := shield_regular_extended hn hr hy hm
  exact ⟨mirror_analytic hn hs,mirror_deriv_ne hn hs,hi⟩

theorem mirrorInverse_extended (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    AnalyticAt ℂ (mirrorInverse n) (imageTip n * v) := by
  have hs := (extended_fiber hn hr hv).spec
  obtain ⟨ha,hi⟩ := shield_regular_extended hn hr hs.1
    (show mirror n _ ∈ extendedTarget n c from ⟨v,hv,hs.2.symm⟩)
  have h := extended_fiber hn hr hv
  rw [← hs.2] at h ⊢
  exact h.enclosedInverse_analytic (shield_compact hn) (mirror_continuousOn hn)
    (mirror_analytic hn ha) (mirror_deriv_ne hn ha) hi

theorem normalInverse_analytic (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    AnalyticOnNhd ℂ (normalInverse n) (wedge c) := by
  intro v hv
  exact ((mirrorInverse_extended hn hr hv).comp (analyticAt_const.mul analyticAt_id)).div_const

theorem threshold_normalInverse (hn : 4 ≤ n) (v : ℂ) :
    threshold n * normalInverse n v = mirrorInverse n (imageTip n * v) := by
  exact mul_div_cancel₀ _ (threshold_ne hn)

theorem normalInverse_cap (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    normalInverse n v ∈ cap := by
  rw [cap_iff hn,threshold_normalInverse hn]
  exact (extended_fiber hn hr hv).spec.1

theorem normal_normalInverse (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    normal n (normalInverse n v) = v := by
  rw [normal,threshold_normalInverse hn]
  have he : mirror n (mirrorInverse n (imageTip n * v)) = imageTip n * v := (extended_fiber hn hr hv).spec.2
  rw [he,mul_div_cancel_left₀ _ (imageTip_ne n)]

theorem normalInverse_wedge (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    normalInverse n v ∈ wedge (99/100) := by
  apply hr.inside _ (normalInverse_cap hn hr hv)
  rwa [normal_normalInverse hn hr hv]

theorem mirror_tip_unique (hn : 4 ≤ n) (hy : y ∈ shield n)
    (he : mirror n y = imageTip n) : y = threshold n := by
  by_cases hs : y ∈ slit n
  · have ht : Tendsto (mirrorInverse n) (𝓝[ball 0 (rho n)] (imageTip n)) (𝓝 y) := by
      rw [tendsto_def]
      intro U hU
      rw [← eventually_mem_set,eventually_nhdsWithin_iff,← he,
        ← (mirror_analytic hn hs).hasStrictDerivAt.map_nhds_eq (mirror_deriv_ne hn hs),eventually_map]
      filter_upwards [hU,(slit_open n).mem_nhds hs] with t ht hts h
      rw [Set.mem_preimage,mirrorInverse_mirror hn hts (regular_of_norm (by simpa [mem_ball] using h))]
      exact ht
    have := threshold_cluster hn
    have hlim := ht.comp (mirror_maps_inner hn)
    have hθ : Tendsto (mirrorInverse n ∘ mirror n) (𝓝[inner n] (threshold n)) (𝓝 (threshold n)) := by
      apply (tendsto_id.mono_left (nhdsWithin_le_nhds (s := inner n) (a := threshold n))).congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (mirrorInverse_mirror_of_norm hn (mem_inner.mp hu)).symm
    exact tendsto_nhds_unique hlim hθ
  exact (shield_cases hn hy).resolve_left hs

theorem normal_tip_unique (hn : 4 ≤ n) (hz : z ∈ cap) (he : normal n z = 1) : z = 1 := by
  apply mul_left_cancel₀ (threshold_ne hn)
  rw [mul_one]
  apply mirror_tip_unique hn ((cap_iff hn).mp hz)
  exact (div_eq_one_iff_eq (imageTip_ne n)).mp he

theorem normalInverse_tendsto (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    Tendsto (normalInverse n) (𝓝[wedge c] 1) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := cap \ ball 1 ε
  have hK : IsCompact (normal n '' K) := (cap_compact.diff isOpen_ball).image_of_continuousOn
    ((normal_continuous hn).mono sdiff_subset)
  have h₁ : (1:ℂ) ∈ (normal n '' K)ᶜ := by
    rintro ⟨z,hz,he⟩
    exact hz.2 ((normal_tip_unique hn hz.1 he).symm ▸ mem_ball_self hε)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hK.isClosed.isOpen_compl.mem_nhds h₁)] with v hv h
  by_contra h'
  exact h ⟨_,⟨normalInverse_cap hn hr hv,h'⟩,normal_normalInverse hn hr hv⟩

theorem normalInverse_tendsto_cap (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    Tendsto (normalInverse n) (𝓝[wedge c] 1) (𝓝[cap] 1) := by
  exact tendsto_nhdsWithin_iff.mpr ⟨normalInverse_tendsto hn hr,
    eventually_mem_nhdsWithin.mono (fun _ h => normalInverse_cap hn hr h)⟩

theorem normalInverse_bound (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    ∀ᶠ v in 𝓝[wedge c] (1:ℂ), ‖normalInverse n v - 1‖ ≤ 2 * ‖v-1‖ := by
  filter_upwards [self_mem_nhdsWithin,(normalInverse_tendsto_cap hn hr).eventually
    (normal_lower hn)] with v hv h
  simpa only [normal_normalInverse hn hr hv] using h

end MirrorPeriods.Sunset
