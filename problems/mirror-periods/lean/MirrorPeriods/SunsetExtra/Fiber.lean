module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Single-valued continuation inside a compact enclosure
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Set

/-- Exactly one preimage in a prescribed compact set. -/
def SingleFiber (f : ℂ → ℂ) (K : Set ℂ) (w : ℂ) := ∃! z, z ∈ K ∧ f z = w

/-- Inverse chosen in the enclosure. Only values with a unique preimage are used. -/
def enclosedInverse (f : ℂ → ℂ) (K : Set ℂ) (w : ℂ) : ℂ := by
  classical
  exact if h : SingleFiber f K w then h.exists.choose else 0

variable {f : ℂ → ℂ} {K V : Set ℂ} {w z u : ℂ}

theorem SingleFiber.spec (hw : SingleFiber f K w) :
    enclosedInverse f K w ∈ K ∧ f (enclosedInverse f K w) = w := by
  rw [enclosedInverse,dite_eq_left hw]
  exact hw.exists.choose_spec

theorem SingleFiber.eval (hw : SingleFiber f K w) (hz : z ∈ K) (he : f z = w) :
    enclosedInverse f K w = z := hw.unique hw.spec ⟨hz,he⟩

private theorem fiber_local (hc : IsCompact K) (hf : ContinuousOn f K)
    (ha : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) (hz : z ∈ interior K)
    (hw : SingleFiber f K (f z)) : ∀ᶠ u in 𝓝 z, SingleFiber f K (f u) := by
  let g := ha.hasStrictDerivAt.localInverse f _ _ hd
  let U := interior {t | g (f t) = t}
  have hi : z ∈ U := mem_interior_iff_mem_nhds.mpr (ha.hasStrictDerivAt.eventually_left_inverse hd)
  have hcomp := (hc.diff (show IsOpen U from isOpen_interior)).image_of_continuousOn
    (hf.mono sdiff_subset)
  have hnot : f z ∈ (f '' (K \ U))ᶜ := by
    rintro ⟨t,⟨ht,ht'⟩,he⟩
    exact ht' ((hw.unique ⟨interior_subset hz,rfl⟩ ⟨ht,he⟩) ▸ hi)
  filter_upwards [ha.continuousAt.preimage_mem_nhds (hcomp.isClosed.isOpen_compl.mem_nhds hnot),
    mem_interior_iff_mem_nhds.mp hz,mem_interior_iff_mem_nhds.mp hi] with u hu huK huU
  refine ⟨u,⟨huK,rfl⟩,?_⟩
  rintro v ⟨hv,he⟩
  have hvU : v ∈ U := by
    by_contra h
    exact hu ⟨v,⟨hv,h⟩,he⟩
  have hv' : g (f v) = v := show v ∈ {t | g (f t) = t} from interior_subset hvU
  exact hv'.symm.trans ((congrArg g he).trans huU)

theorem SingleFiber.enclosedInverse_analytic (hw : SingleFiber f K (f z))
    (hc : IsCompact K) (hf : ContinuousOn f K) (ha : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) (hz : z ∈ interior K) :
    AnalyticAt ℂ (enclosedInverse f K) (f z) := by
  apply (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp
  apply (analyticAt_id (𝕜 := ℂ)).congr
  filter_upwards [fiber_local hc hf ha hd hz hw,mem_interior_iff_mem_nhds.mp hz] with t ht htK
  exact (ht.eval htK rfl).symm

private theorem fiber_image (ha : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) (hz : z ∈ interior K) {U : Set ℂ} (ho : IsOpen U)
    (hu : z ∈ U) : ∀ᶠ w in 𝓝 (f z), ∃ t ∈ K, t ∈ U ∧ f t = w := by
  rw [← ha.hasStrictDerivAt.map_nhds_eq hd,eventually_map]
  filter_upwards [mem_interior_iff_mem_nhds.mp hz,ho.mem_nhds hu] with t ht htU
  exact ⟨t,ht,htU,rfl⟩

private theorem fiber_many (hc : IsCompact K) (hf : ContinuousOn f K)
    (hs : ∀ z ∈ K, f z = w → AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧ z ∈ interior K)
    (hw : ¬ SingleFiber f K w) : ∀ᶠ t in 𝓝 w, ¬ SingleFiber f K t := by
  by_cases h : w ∈ f '' K
  · obtain ⟨z,hz,he⟩ := h
    have h' : ∃ u ∈ K, f u = w ∧ u ≠ z := by
      by_contra! h'
      exact hw ⟨z,⟨hz,he⟩,fun v hv => h' v hv.1 hv.2⟩
    obtain ⟨u,hu,hu',hne⟩ := h'
    obtain ⟨U,V,hU,hV,hUu,hVz,hdis⟩ := t2_separation hne
    obtain ⟨haz,hdz,hiz⟩ := hs z hz he
    obtain ⟨hau,hdu,hiu⟩ := hs u hu hu'
    have huV := fiber_image hau hdu hiu hU hUu
    have hzV := fiber_image haz hdz hiz hV hVz
    rw [he] at hzV
    rw [hu'] at huV
    filter_upwards [huV,hzV] with t ht ht'
    obtain ⟨x,hx,hxU,hex⟩ := ht
    obtain ⟨y,hy,hyV,hey⟩ := ht'
    intro h
    exact Set.disjoint_left.mp hdis hxU (h.unique ⟨hy,hey⟩ ⟨hx,hex⟩ ▸ hyV)
  filter_upwards [(hc.image_of_continuousOn hf).isClosed.isOpen_compl.mem_nhds h] with t ht
  intro h'
  exact ht ⟨_,h'.spec⟩

/-- A compact set whose regular fibers stay away from the boundary has
locally constant single-fiber locus. This avoids global injectivity hypotheses. -/
theorem SingleFiber.propagate (hw : SingleFiber f K w) (hwV : w ∈ V)
    (hV : IsPreconnected V) (hc : IsCompact K) (hf : ContinuousOn f K)
    (hs : ∀ z ∈ K, f z ∈ V → AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧ z ∈ interior K)
    (hu : u ∈ V) : SingleFiber f K u := by
  let S := {w | SingleFiber f K w}
  have ho : ∀ t ∈ V, t ∈ S → t ∈ interior S := by
    intro t ht htS
    obtain ⟨z,⟨hz,rfl⟩,_⟩ := (show SingleFiber f K t from htS)
    obtain ⟨ha,hd,hi⟩ := hs z hz ht
    rw [mem_interior_iff_mem_nhds,← ha.hasStrictDerivAt.map_nhds_eq hd]
    exact fiber_local hc hf ha hd hi htS
  have hU : V ⊆ interior S ∪ interior Sᶜ := by
    intro t ht
    by_cases h : t ∈ S
    · exact Or.inl (ho t ht h)
    right
    apply mem_interior_iff_mem_nhds.mpr
    exact fiber_many hc hf (fun z hz he => hs z hz (he ▸ ht)) h
  have hd : Disjoint (interior S) (interior Sᶜ) :=
    (disjoint_compl_right (a := S)).mono interior_subset interior_subset
  exact show u ∈ S from interior_subset (hV.subset_left_of_subset_union isOpen_interior isOpen_interior hd hU
    ⟨w,hwV,ho w hwV hw⟩ hu)

end MirrorPeriods.Sunset
