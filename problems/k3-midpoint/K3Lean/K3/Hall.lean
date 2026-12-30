import K3.Quadrature
import Mathlib.Topology.UrysohnsLemma

/-! Hall's inequality for the limiting contact relation on the boundary.
The relation can have multiple contacts on either side. -/

open Posture MeasureTheory Set Filter
noncomputable section
namespace K3.Hall
open K3.Localization

local instance hallCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

variable {A B : Set Boundary}

/-- All possible source points in contact with the target set A. -/
def shadow (A : Set Boundary) := Prod.fst '' (contact ∩ Prod.snd ⁻¹' A)

theorem mem_shadow {x : Boundary} : x ∈ shadow A ↔ ∃ y ∈ A, (x,y) ∈ contact := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨hxy,hy⟩,rfl⟩
    exact ⟨y,hy,hxy⟩
  · rintro ⟨y,hy,hxy⟩
    exact ⟨(x,y),⟨hxy,hy⟩,rfl⟩

theorem compact_shadow (ha : IsCompact A) : IsCompact (shadow A) :=
  (contact_closed.inter (ha.isClosed.preimage continuous_snd)).isCompact.image continuous_fst

/-- Uniform localization excludes all finite winners outside the given
neighborhood of the limiting contact image, including at ties. -/
theorem localized (ha : IsCompact A) (hb : IsOpen B) (h : shadow A ⊆ B) :
    ∀ᶠ k in atTop, ∀ [NeZero k], ∀ α : Point k, ∀ y ∈ A,
      y ∈ cell weight α → site α ∈ B := by
  let O : Set (Boundary × Boundary) := Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' Aᶜ
  have ho : IsOpen O := (hb.preimage continuous_fst).union
    (ha.isClosed.isOpen_compl.preimage continuous_snd)
  have hc : contact ⊆ O := by
    rintro ⟨x,y⟩ hxy
    by_cases hy : y ∈ A
    · exact Or.inl (h (mem_shadow.mpr ⟨y,hy,hxy⟩))
    · exact Or.inr hy
  filter_upwards [localize_weights ho hc] with k hk
  intro inst α y hy hc
  exact (hk α y hc).resolve_right (fun hnot => hnot hy)

theorem test_bound (ha : IsCompact A) (hb : IsOpen B) (h : shadow A ⊆ B)
    {f : Boundary → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hf : ∀ x ∈ B, f x = 1) :
    μ.real A ≤ ∫ x, f x ∂μ := by
  apply ge_of_tendsto (Quadrature.converges_boundary f hc)
  filter_upwards [localized ha hb h, eventually_gt_atTop 0] with k hk hpos
  have : NeZero k := ⟨hpos.ne'⟩
  rw [Quadrature.mean_eq, Finset.sum_div, ← cell_sum_on (weight_noTies k)]
  refine Finset.sum_le_sum fun α _ => ?_
  rcases (cell weight α ∩ A).eq_empty_or_nonempty with he|⟨y,hy,hya⟩
  · rw [he,measureReal_empty]
    exact div_nonneg (hn _) (Nat.cast_nonneg _)
  · rw [hf _ (hk α y hya hy), ← (weight_spec k).1 α]
    exact measureReal_mono inter_subset_left

theorem mass_open (ha : IsCompact A) (hb : IsOpen B)
    (h : ∀ y ∈ A, ∀ x : Boundary, (x,y) ∈ contact → x ∈ B) :
    μ.real A ≤ μ.real B := by
  have hs : shadow A ⊆ B := fun x hx =>
    (mem_shadow.mp hx).elim fun y hy => h y hy.1 x hy.2
  obtain ⟨K,hK,-,hAK,hKB⟩ := exists_compact_closed_between (compact_shadow ha) hb hs
  obtain ⟨f,hf,hz,hc,hr⟩ := exists_continuous_one_zero_of_isCompact hK hb.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKB)
  have hi : Integrable f μ := f.continuous.integrable_of_hasCompactSupport hc
  have hj : Integrable (B.indicator (fun _ : Boundary => (1:ℝ))) μ :=
    (integrable_const _).indicator hb.measurableSet
  refine (test_bound ha isOpen_interior hAK f.continuous (fun x => (hr x).1)
    (fun _ hx => hf (interior_subset hx))).trans ?_
  have ht : ∀ x, f x ≤ B.indicator (fun _ : Boundary => (1:ℝ)) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact (hr x).2
    · rw [indicator_of_notMem hx]
      exact (hz hx).le
  simpa only [integral_indicator hb.measurableSet, setIntegral_const,smul_eq_mul,mul_one]
    using integral_mono hi hj ht

theorem mass (ha : IsCompact A) (hb : IsCompact B)
    (h : ∀ y ∈ A, ∀ x : Boundary, (x,y) ∈ contact → x ∈ B) :
    μ.real A ≤ μ.real B := by
  apply ENNReal.toReal_mono (measure_ne_top μ B)
  rw [hb.measure_eq_iInf_isOpen]
  refine le_iInf fun U => le_iInf fun hBU => le_iInf fun hU => ?_
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top μ U)).mp
    (mass_open ha hU (fun y hy x hxy => hBU (h y hy x hxy)))

/-- Contact images expand mass. Only the initial set must be measurable.
Use the outer measure of the target when its measurability is unknown. -/
theorem mass_measurable (ha : MeasurableSet A)
    (h : ∀ y ∈ A, ∀ x : Boundary, (x,y) ∈ contact → x ∈ B) :
    μ.real A ≤ μ.real B := by
  apply ENNReal.toReal_mono (measure_ne_top μ B)
  rw [ha.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ A)]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  have hm : μ.real K ≤ μ.real (shadow K) :=
    mass hK (compact_shadow hK) (fun y hy _ hxy => mem_shadow.mpr ⟨y,hy,hxy⟩)
  apply le_trans ((ENNReal.toReal_le_toReal (measure_ne_top μ K)
    (measure_ne_top μ (shadow K))).mp hm)
  apply measure_mono
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_shadow.mp hx
  exact h y (hKA hy) x hxy

/-- Reversing the roles of the marginals requires no symmetry of contact. -/
theorem mass_source (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ∀ x ∈ A, ∀ y : Boundary, (x,y) ∈ contact → y ∈ B) :
    μ.real A ≤ μ.real B := by
  have hm : μ.real Bᶜ ≤ μ.real Aᶜ :=
    mass_measurable hb.compl (fun y hy x hxy hx => hy (h x hx y hxy))
  rw [measureReal_compl ha,measureReal_compl hb] at hm
  linarith only [hm]

end K3.Hall
