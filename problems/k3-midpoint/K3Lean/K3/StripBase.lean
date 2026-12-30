import K3.SelfDual

/-! A compact test strip within a fixed facet. -/
noncomputable section
open Posture Set MeasureTheory Filter
open scoped ENNReal
namespace K3.StripBase
open FacetArea
local instance baseCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

def box (ε : ℝ) := Icc (![1/4, ε/2] : Plane) ![1/2, ε]

theorem box_vol {ε : ℝ} (hp : 0 < ε) : volume.real (box ε) = ε/8 := by
  have h : (![1/4, ε/2] : Plane) ≤ ![1/2, ε] := by
    intro i
    fin_cases i <;> simp <;> linarith
  rw [Measure.real, box, Real.volume_Icc_pi_toReal h, Fin.prod_univ_two]
  simp
  ring

def region (a b c : Boundary) (ε : ℝ) : Set Boundary :=
  (fun y : Boundary => (y : Ambient)) ⁻¹' (blend a b c '' box ε)

theorem compact (a b c : Boundary) (ε : ℝ) : IsCompact (region a b c ε) := by
  have hf : Continuous (blend a b c) := by
    apply continuous_pi
    intro i
    unfold blend
    fun_prop
  exact (((isCompact_Icc.image hf).isClosed).preimage SimplexBoundary.continuous_coe).isCompact

variable {a b c : Boundary} {ε : ℝ} {u : Plane}

theorem inside (hu : u ∈ box ε) : u 0 ∈ Icc (1/4:ℝ) (1/2) ∧ u 1 ∈ Icc (ε/2) ε :=
  ⟨⟨hu.1 0, hu.2 0⟩,⟨hu.1 1, hu.2 1⟩⟩

theorem triangle (hp : 0 < ε) (he : ε ≤ 1/4) (hu : u ∈ box ε) : u ∈ strictT := by
  obtain ⟨⟨h0,h1⟩,h2,h3⟩ := inside hu
  exact ⟨by linarith, by linarith, by linarith⟩

theorem shape (he : ε ≤ 1/4) {y : Boundary} (hy : y ∈ region a b c ε) :
    ∃ s t : ℝ, s ∈ Icc (1/4:ℝ) (3/4) ∧ t ∈ Icc (ε/2) ε ∧
      ∀ i, y i = (1-t)*((1-s)*a i+s*b i)+t*c i := by
  obtain ⟨u,hu,hy⟩ := hy
  obtain ⟨⟨h0,h1⟩,ht⟩ := inside hu
  have ht0 := ht.1
  have ht1 := ht.2
  have hp : 0 < 1-u 1 := by linarith
  refine ⟨u 0 / (1-u 1),u 1,⟨(le_div_iff₀ hp).mpr (by linarith),
    (div_le_iff₀ hp).mpr (by linarith)⟩,ht,fun i => ?_⟩
  refine (congrFun hy i).symm.trans ?_
  unfold blend
  field_simp
  ring

theorem blend_box (a b c : Plane) (hp : 0 < ε) :
    volume.real (blend a b c '' box ε) = |det a b c| * ε / 8 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]
  have hd : LinearMap.det (Matrix.toLin' A) = det a b c := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    rfl
  have h : blend a b c '' box ε =
      (fun x => a + x) '' ((Matrix.toLin' A) '' box ε) := by
    rw [image_image]
    apply image_congr
    intro u _
    funext i
    fin_cases i <;> norm_num [blend, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, A] <;> ring
  rw [Measure.real, h, shift_volume, volume.addHaar_image_linearMap, hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  change _ * volume.real (box ε) = _
  rw [box_vol hp]
  ring


theorem area (σ : Equiv.Perm (Fin 4)) (ha : a (σ 0) = 0) (hb : b (σ 0) = 0)
    (hc : c (σ 0) = 0) (hp : 0 < ε) (he : ε ≤ 1/4) :
    μ.real (region b a c ε) = |det (coords σ b) (coords σ a) (coords σ c)| * ε/16 := by
  have hs : region b a c ε ⊆ SimplexBoundary.facet (σ 0) := by
    rintro y ⟨u,hu,hy⟩
    exact cone_subset hb ha hc ⟨u,triangle hp he hu,hy⟩
  have h := measure_coords σ hs
  have eq : coords σ '' region b a c ε =
      blend (coords σ b) (coords σ a) (coords σ c) '' box ε := by
    ext z
    constructor
    · rintro ⟨x,⟨u,hu,hx⟩,rfl⟩
      refine ⟨u,hu,?_⟩
      funext j
      fin_cases j
      · exact congrFun hx (σ 1)
      · exact congrFun hx (σ 2)
    · rintro ⟨u,hu,rfl⟩
      refine ⟨SimplexBoundary.mk _ (blend_valid hb ha hc (triangle hp he hu)), ⟨u,hu,rfl⟩,?_⟩
      funext j
      fin_cases j <;> rfl
  rw [eq, blend_box _ _ _ hp] at h
  linarith only [h]

end K3.StripBase
