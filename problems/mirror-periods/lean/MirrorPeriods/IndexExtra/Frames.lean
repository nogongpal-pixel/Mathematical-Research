module

public import MirrorPeriods.IndexExtra.QuasiSmooth
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tangent tuples and frames on the punctured hypersurface
-/

@[expose] public section
namespace MirrorPeriods.Index

open Matrix Finset

variable {n : ℕ}

abbrev Rows (n : ℕ) := Matrix (Coord n) (Coord n) ℂ

def TangentRows (x : Cone n) (A : Rows n) : Prop :=
  ∀ i, differential x.coord (A i) = 0

noncomputable def normal (x : Cone n) : Ambient n :=
  Classical.choose (exists_normal x)

theorem normal_deriv (x : Cone n) : differential x.coord (normal x) = 1 :=
  Classical.choose_spec (exists_normal x)

theorem TangentRows.singular {x : Cone n} {A : Rows n} (h : TangentRows x A) :
    A.det = 0 := by
  by_contra hdet
  have hu := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨v,hv⟩ := vecMul_surjective_iff_isUnit.mpr hu (normal x)
  have hh := normal_deriv x
  change v ᵥ* A = normal x at hv
  rw [← hv,vecMul_eq_sum,map_sum] at hh
  simp [map_smul,h _] at hh

/-- One row is reserved for the Euler direction and a second for a normal.
The remaining rows represent the n arguments of the form on the projective quotient. -/
def eulerRow (n : ℕ) : Coord n := .inr (pairedSlot n)
def normalRow (n : ℕ) : Coord n := .inr (finalSlot n)

theorem rows_ne (n : ℕ) : eulerRow n ≠ normalRow n :=
  fun h => distinct_slots n (Sum.inr.inj h)

noncomputable def frame (x : Cone n) (A : Rows n) (N : Ambient n) :=
  (A.updateRow (eulerRow n) (eulerVector x.coord)).updateRow (normalRow n) N

theorem frame_euler (x : Cone n) (A : Rows n) (N : Ambient n) :
    frame x A N (eulerRow n) = eulerVector x.coord := by
  rw [frame,updateRow_ne (rows_ne n),updateRow_self]

theorem frame_normal (x : Cone n) (A : Rows n) (N : Ambient n) :
    frame x A N (normalRow n) = N := by
  rw [frame,updateRow_self]

theorem frame_other (x : Cone n) (A : Rows n) (N : Ambient n) {i : Coord n}
    (he : i ≠ eulerRow n) (hn : i ≠ normalRow n) : frame x A N i = A i := by
  rw [frame, updateRow_ne hn, updateRow_ne he]

variable {x : Cone n} {A : Rows n}

theorem TangentRows.frame_zero (h : TangentRows x A) {N : Ambient n}
    (hN : differential x.coord N = 0) : (frame x A N).det = 0 := by
  apply TangentRows.singular (x := x)
  intro i
  by_cases hi : i = eulerRow n
  · rw [hi, frame_euler, euler_tangent]
  by_cases hi' : i = normalRow n
  · rw [hi',frame_normal,hN]
  rw [frame_other _ _ _ hi hi',h i]

/-- Residue of the coordinate volume, contracted with the weighted Euler vector. -/
noncomputable def residue (x : Cone n) (A : Rows n) : ℂ :=
  (frame x A (normal x)).det

theorem frame_det (h : TangentRows x A) (N : Ambient n) :
    (frame x A N).det = differential x.coord N * residue x A := by
  let c := differential x.coord N
  have ht : differential x.coord (N-c • normal x) = 0 := by
    rw [map_sub,map_smul,normal_deriv,smul_eq_mul,mul_one,sub_self]
  have hz := h.frame_zero ht
  have he : N = c • normal x + (N-c • normal x) := by abel
  unfold frame at hz ⊢
  rw [he,det_updateRow_add,det_updateRow_smul,hz,add_zero]
  rw [← he]; rfl

theorem normal_independent (h : TangentRows x A) {N : Ambient n}
    (hN : differential x.coord N = 1) : (frame x A N).det = residue x A := by
  rw [frame_det h,hN,one_mul]

theorem residue_chart (h : TangentRows x A) (j : Coord n)
    (hj : differential x.coord (axis j) ≠ 0) :
    residue x A = (frame x A (axis j)).det / differential x.coord (axis j) := by
  rw [frame_det h,mul_div_cancel_left₀ _ hj]

/-- Changing a representative of a projective tangent vector by the infinitesimal
grading direction does not affect the residue. -/
theorem residue_horizontal (x : Cone n) (A : Rows n) (i : Coord n) (c : ℂ) :
    residue x (A.updateRow i (A i+c • eulerVector x.coord)) = residue x A := by
  by_cases he : i=eulerRow n
  · rw [he,residue,frame,updateRow_idem]; rfl
  by_cases hn : i=normalRow n
  · rw [hn,residue,frame,updateRow_comm _ (rows_ne n).symm,updateRow_idem]; rfl
  have h := det_updateRow_add_smul_self (frame x A (normal x)) he c
  rw [frame_other _ _ _ he hn,frame_euler] at h
  rw [residue,frame,updateRow_comm _ he,updateRow_comm _ hn]
  exact h

theorem residue_vertical (x : Cone n) (A : Rows n) (i : Coord n)
    (he : i ≠ eulerRow n) (hn : i ≠ normalRow n) (hi : A i = eulerVector x.coord) :
    residue x A = 0 := by
  apply det_zero_of_row_eq he
  rw [frame_other _ _ _ he hn,frame_euler,hi]

end MirrorPeriods.Index
