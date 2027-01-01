/-
Model ID: GPT-6 (exact ID unavailable)
Iwasawa summation for the full group via disjoint chart partitions.
-/
import Cosets
import Rect
import Decomposition

noncomputable section
namespace BKN.Five
open MeasureTheory Filter Topology Metric TopologicalSpace
local instance : MeasurableSpace F := borel F
local instance : BorelSpace F := ⟨rfl⟩

abbrev tile (d : ℕ) (i : ℤ × ℤ) := chart (sample d i.1 i.2)
def layer (d : ℕ) := ⋃ i, tile d i

private lemma chart_open (d : ℕ) (i : ℤ × ℤ) (p : Plane) :
    IsOpen {p' | K ((sample d i.1 i.2 p)⁻¹ * sample d i.1 i.2 p')} := by
  have e : {p' | K ((sample d i.1 i.2 p)⁻¹ * sample d i.1 i.2 p')} =
      closedBall p.1 ((5:ℝ)^(-(2*i.1))) ×ˢ closedBall p.2 ((5:ℝ)^(-(2*i.2))) := by
    ext x
    simp only [Set.mem_setOf_eq, sample_equiv d d i i p x, true_and, Set.mem_prod,
      mem_closedBall, dist_eq_norm_sub]
  rw [e]
  exact (IsUltrametricDist.isOpen_closedBall _ (by positivity)).prod
    (IsUltrametricDist.isOpen_closedBall _ (by positivity))

private lemma chart_volume (d : ℕ) (i : ℤ × ℤ) (p : Plane) :
    μ.real {p' | K ((sample d i.1 i.2 p)⁻¹ * sample d i.1 i.2 p')} =
      (5:ℝ)^(-(2*(i.1+i.2))) := by
  have e : {p' | K ((sample d i.1 i.2 p)⁻¹ * sample d i.1 i.2 p')} =
      {p' : Plane | ‖p'.1 - p.1‖ ≤ (5:ℝ)^(-(2*i.1)) ∧
        ‖p'.2 - p.2‖ ≤ (5:ℝ)^(-(2*i.2))} := by
    ext x
    simp only [Set.mem_setOf_eq, sample_equiv d d i i p x, true_and]
  rw [e, rectMass]

private lemma tile_eq {d d' : ℕ} {i i' : ℤ × ℤ} {g : G}
    (h : g ∈ tile d i) (h' : g ∈ tile d' i') : d = d' ∧ i = i' := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨p',hp'⟩ := h'
  have he := (sample_equiv d d' i i' p p').mp (cell_overlap hp hp')
  exact ⟨he.1,he.2.1⟩

private lemma tile_disjoint (d : ℕ) : Pairwise (Function.onFun Disjoint (tile d)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (tile_eq hx hy).2

private lemma layer_disjoint : Pairwise (Function.onFun Disjoint layer) := by
  intro d d' h
  apply Set.disjoint_left.mpr
  intro g hg hg'
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hg
  obtain ⟨i',hi'⟩ := Set.mem_iUnion.mp hg'
  exact h (tile_eq hi hi').1

private lemma cover_le (g : G) (h : ‖(g.1:F)‖ ≤ 1) : g ∈ ⋃ d, layer d := by
  obtain ⟨d,i,p,k,hk,he⟩ := decomp g h
  refine Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨i, p, ?_⟩⟩
  change K ((sample d i.1 i.2 p)⁻¹ * g)
  rw [he, inv_mul_cancel_left]
  exact hk

variable [MeasurableSpace G] [MeasurableMul G] (dg : Measure G) [dg.IsMulLeftInvariant]

theorem measureTerm_eq (hK : MeasurableSet {g | K g}) (mass : dg {g | K g} = 1)
    (r : G → ℂ) (hi : Integrable r dg) (hr : ∀ g k, K k → r (g*k) = r g)
    (d : ℕ) (i : ℤ × ℤ) :
    measureTerm r d i = ∫ g in tile d i, r g ∂dg := by
  have e := chart_integral dg hK mass (sample d i.1 i.2) (chart_open d i)
    _ (zpow_ne_zero _ (by norm_num : (5:ℝ) ≠ 0)) (chart_volume d i) r hi hr
  unfold measureTerm
  rw [e, Complex.ofReal_zpow, Complex.ofReal_ofNat, ← mul_assoc,
    ← zpow_add₀ (by norm_num : (5:ℂ) ≠ 0), add_neg_cancel, zpow_zero, one_mul]

theorem iwasawa_of_mass (hK : MeasurableSet {g | K g}) (mass : dg {g | K g} = 1) :
    Iwasawa dg := by
  intro r hi hr hz
  have mt (d : ℕ) (i : ℤ × ℤ) : MeasurableSet (tile d i) :=
    chart_measurable hK _ (chart_open d i)
  have ml (d : ℕ) : MeasurableSet (layer d) := MeasurableSet.iUnion (mt d)
  refine ⟨fun d => ∫ g in layer d, r g ∂dg, fun d => ?_, ?_⟩
  · exact (hasSum_integral_iUnion (mt d) (tile_disjoint d) hi.integrableOn).congr_fun
      (measureTerm_eq dg hK mass r hi hr d)
  · have h := hasSum_integral_iUnion ml layer_disjoint hi.integrableOn
    have hzero : ∀ g ∉ ⋃ d, layer d, r g = 0 :=
      fun g hg => hz g (lt_of_not_ge (fun hle => hg (cover_le g hle)))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at h
    exact h

end BKN.Five
#print axioms BKN.Five.iwasawa_of_mass
