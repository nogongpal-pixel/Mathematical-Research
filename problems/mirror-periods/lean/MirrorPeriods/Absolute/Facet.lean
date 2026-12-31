module

public import MirrorPeriods.Counterexample
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The primitive normal and distance-two facet in the seven-column example
-/

@[expose] public section
noncomputable section
open Finset
open scoped Pointwise
namespace MirrorPeriods.BS


/-- The integral functional (1,1,1,0). -/
def normal : Space →ₗ[ℝ] ℝ :=
  let p : Fin 4 → Space →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  p 0 + p 1 + p 2

def faceOrigin : Space := ![1,2,-1,-1]

def faceDirs : Fin 3 → Space := ![![1,-1,0,0], ![-1,-1,2,0], ![0,0,0,1]]

def supportFace : Set Space := {x ∈ delta | normal x = 2}

theorem normal_apply (x : Space) : normal x = x 0 + x 1 + x 2 := rfl

theorem integral_primitive : MirrorPeriods.Lattice.IntegralNormal normal ∧
    ∃ z : Lattice, normal (realPoint z) = 1 := by
  refine ⟨fun z => ⟨z 0 + z 1 + z 2,?_⟩,v 0,?_⟩
  · simp [normal_apply,MirrorPeriods.Lattice.embed]
  norm_num [normal_apply,realPoint,v]

theorem support_le {x : Space} (hx : x ∈ delta) : normal x ≤ 2 :=
  (abs_le.mp (delta_subset hx).2.2.2).2

theorem face_mem {x y z : Space}
    (hx : x = realPoint (v 0) ∨ x = realPoint (v 1))
    (hy : y = realPoint (v 2) ∨ y = realPoint (v 3))
    (hz : z = realPoint (v 6) ∨ z = 0) : x+y+z ∈ supportFace := by
  constructor
  · have h₁ : x ∈ triangle (realPoint (v 0)) (realPoint (v 1)) :=
      subset_convexHull ℝ _ (by simp [hx])
    have h₂ : y ∈ triangle (realPoint (v 2)) (realPoint (v 3)) :=
      subset_convexHull ℝ _ (by simp [hy])
    have h₃ : (0:Space) ∈ triangle (realPoint (v 4)) (realPoint (v 5)) :=
      subset_convexHull ℝ _ (Set.mem_insert _ _)
    have h₄ : z ∈ convexHull ℝ ({0,realPoint (v 6)} : Set Space) :=
      subset_convexHull ℝ _ (by simp [hz.symm])
    simpa [delta] using Set.add_mem_add (Set.add_mem_add (Set.add_mem_add h₁ h₂) h₃) h₄
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    norm_num [normal_apply,realPoint,v]

theorem origin_mem : faceOrigin ∈ supportFace := by
  have he : faceOrigin = realPoint (v 1) + realPoint (v 3) + realPoint (v 6) := by
    norm_num [faceOrigin,realPoint,v,funext_iff,Fin.forall_fin_succ]
  rw [he]
  exact face_mem (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)

theorem directions_mem (i : Fin 3) : faceOrigin + faceDirs i ∈ supportFace := by
  have h₀ := face_mem (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  have h₁ := face_mem (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  have h₂ := face_mem (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  fin_cases i
  · convert h₀ using 1
    norm_num [faceOrigin,faceDirs,realPoint,v,funext_iff,Fin.forall_fin_succ]
  · convert h₁ using 1
    norm_num [faceOrigin,faceDirs,realPoint,v,funext_iff,Fin.forall_fin_succ]
  convert h₂ using 1
  norm_num [faceOrigin,faceDirs,realPoint,v,funext_iff,Fin.forall_fin_succ]

theorem dirs_independent : LinearIndependent ℝ faceDirs := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  norm_num [faceDirs,Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ] at hg ⊢
  grind

def tangent : Submodule ℝ Space :=
  Submodule.span ℝ {z | ∃ x ∈ supportFace, ∃ y ∈ supportFace, x-y=z}

theorem tangent_eq : tangent = Submodule.span ℝ (Set.range faceDirs) := by
  apply le_antisymm
  · rw [tangent,Submodule.span_le]
    rintro z ⟨x,hx,y,hy,rfl⟩
    have h : normal (x-y) = 0 := by rw [map_sub,hx.2,hy.2,sub_self]
    let z := x-y
    have hz : z 0 + z 1 + z 2 = 0 := h
    let c : Fin 3 → ℝ := ![z 0 + z 2/2,z 2/2,z 3]
    have he : (∑ i, c i • faceDirs i) = z := by
      norm_num [c,faceDirs,Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ]
      grind
    change z ∈ Submodule.span ℝ (Set.range faceDirs)
    rw [← he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨_,directions_mem i,_,origin_mem,add_sub_cancel_left _ _⟩

/-- A facet at lattice distance two, independently of the coefficient obstruction. -/
theorem distance_two :
    MirrorPeriods.Lattice.IntegralNormal normal ∧ (∃ z : Lattice, normal (realPoint z) = 1) ∧
    (∀ x ∈ delta, normal x ≤ 2) ∧ supportFace.Nonempty ∧ Module.finrank ℝ tangent = 3 := by
  refine ⟨integral_primitive.1,integral_primitive.2,fun _ => support_le,⟨_,origin_mem⟩,?_⟩
  rw [tangent_eq,finrank_span_eq_card dirs_independent,Fintype.card_fin]

theorem omitted_witness : v 0 + v 1 ≠ 0 ∧
    ∀ i, ∃ k : Exponent, (∀ x, rowMap x = i → k x = 0) ∧
      Rows.relation v (Rows.asInt k) = v 0 + v 1 := by
  refine ⟨by decide,fun i => ?_⟩
  by_cases hi : i = 0
  · subst i
    refine ⟨indexOf ![0,0,1,1,0,0,0],?_,?_⟩
    · simp [rowMap,indexOf,Fin.forall_fin_succ]
    norm_num [Rows.relation,Rows.asInt,indexOf,v,Fin.sum_univ_succ,funext_iff,Fin.forall_fin_succ]
  refine ⟨indexOf ![1,1,0,0,0,0,0],?_,?_⟩
  · simp [rowMap,indexOf,Fin.forall_fin_succ,Ne.symm hi]
  norm_num [Rows.relation,Rows.asInt,indexOf,v,Fin.sum_univ_succ,funext_iff,Fin.forall_fin_succ]

end MirrorPeriods.BS
