module

public import MirrorPeriods.IndexExtra.LocalRegular
public import MirrorPeriods.IndexExtra.Volume

/-!
# Polynomial tangent fields on the punctured cone
-/

@[expose] public section
namespace MirrorPeriods.Index

open Matrix Finset

variable {n : ℕ}

theorem regular_det (hn : 2 ≤ n) (A : Cone n → Rows n)
    (hA : ∀ i j, RegularCoefficient (fun x => A x i j)) :
    RegularCoefficient (fun x => (A x).det) := by
  simp only [det_apply']
  apply regular_sum hn univ (f := fun σ x =>
    ((Equiv.Perm.sign σ:ℤ):ℂ) * ∏ i, A x (σ i) i)
  intro σ
  apply (regular_constant _).mul _ hn
  exact regular_prod hn univ (f := fun i x => A x (σ i) i) fun i => hA _ _

theorem regular_term (hn : 2 ≤ n) (i : Coord n) (v : Ambient n) :
    RegularCoefficient (fun x : Cone n => termLinear x.coord i v) := by
  rcases i with s|i
  · simp only [isolated_term]
    exact ((regular_constant _).mul (.coord _) hn).mul (regular_constant _) hn
  simp only [body_term]
  have hi : RegularCoefficient (n := n) (fun x => x.coord (.inr i)) := .coord _
  refine .add ((hi.pow hn _).mul (regular_constant _) hn) ?_ hn
  exact .mul (.coord _)
    (((regular_constant _).mul (hi.pow hn _) hn).mul (regular_constant _) hn) hn

theorem regular_derivative (hn : 2 ≤ n) (v : Ambient n) :
    RegularCoefficient (fun x : Cone n => differential x.coord v) := by
  simp only [differential_apply]
  exact regular_sum hn univ (f := fun i x => termLinear x.coord i v) fun i => regular_term hn i v

theorem regular_euler (hn : 2 ≤ n) (i : Coord n) :
    RegularCoefficient (fun x : Cone n => eulerVector x.coord i) :=
  (regular_constant (weight i : ℂ)).mul (.coord i) hn

/-- Regular affine tangent fields. Projective tangent vectors are obtained
by reducing their values modulo the Euler line. -/
structure RegularField (n : ℕ) where
  val : ∀ x : Cone n, tangentAt x
  regular : ∀ i, RegularCoefficient (fun x => (val x).val i)

noncomputable def RegularField.projected (F : RegularField n) (x : Cone n) :
    ProjectiveTangent x := (vertical x).mkQ (F.val x)

/-- Clearing the derivative denominator produces a polynomial tangent field. -/
noncomputable def syzygyField (hn : 2 ≤ n) (u v : Ambient n) : RegularField n where
  val x := ⟨differential x.coord u • v - differential x.coord v • u,by
    change differential x.coord (differential x.coord u • v - differential x.coord v • u) = 0
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  ⟩
  regular := by
    intro i
    exact ((regular_derivative hn u).mul (regular_constant (v i)) hn).sub
      ((regular_derivative hn v).mul (regular_constant (u i)) hn) hn

noncomputable def liftField (hn : 2 ≤ n) (x : Cone n) (v : ProjectiveTangent x) :
    RegularField n :=
  syzygyField hn (normal x) (tangentLift x v).val

theorem liftField_projected (hn : 2 ≤ n) (x : Cone n) (v : ProjectiveTangent x) :
    (liftField hn x v).projected x = v := by
  have h : (liftField hn x v).val x = tangentLift x v := by
    apply Subtype.ext
    have hz : differential x.coord (tangentLift x v).val = 0 := (tangentLift x v).property
    simp only [liftField,syzygyField,normal_deriv,hz,one_smul,zero_smul,sub_zero]
  rw [RegularField.projected,h,tangentLift_right]

abbrev FieldFrame (n : ℕ) := Arg n → RegularField n

noncomputable def fieldRows (F : FieldFrame n) (x : Cone n) : Rows n :=
  argRows fun i => ((F i).val x).val

theorem fieldRows_apply (F : FieldFrame n) (x : Cone n) (i : Arg n) :
    fieldRows F x i.val = ((F i).val x).val := argRows_apply _ i

theorem fieldRows_tangent (F : FieldFrame n) (x : Cone n) :
    TangentRows x (fieldRows F x) := by
  intro i
  by_cases hi : i ≠ eulerRow n ∧ i ≠ normalRow n
  · rw [fieldRows_apply F x (⟨i,hi⟩ : Arg n)]
    exact ((F ⟨i,hi⟩).val x).property
  have hz : fieldRows F x i = 0 := by
    funext j
    simp [fieldRows,argRows,hi]
  rw [hz,map_zero]

theorem regular_frame_det (hn : 2 ≤ n) (F : FieldFrame n) (u : Ambient n) :
    RegularCoefficient (fun x : Cone n => (frame x (fieldRows F x) u).det) := by
  apply regular_det hn
  intro i j
  by_cases he : i = eulerRow n
  · simp only [he,frame_euler]
    exact regular_euler hn j
  by_cases hv : i = normalRow n
  · simp only [hv,frame_normal]
    exact regular_constant (u j)
  simp only [frame_other _ _ _ he hv]
  have h (x : Cone n) : fieldRows F x i = ((F ⟨i,he,hv⟩).val x).val :=
    fieldRows_apply _ _ ⟨i,he,hv⟩
  simp only [h]
  exact (F ⟨i,he,hv⟩).regular j

theorem volume_frame (F : FieldFrame n) (x : Cone n) :
    volume x (fun i => (F i).projected x) = residue x (fieldRows F x) := by
  rw [← volume_from_rows (fieldRows_tangent F x)]
  congr 1
  funext i
  apply congrArg (vertical x).mkQ
  exact Subtype.ext (fieldRows_apply F x i).symm

theorem regular_volume (hn : 2 ≤ n) (F : FieldFrame n) :
    RegularCoefficient (fun x : Cone n => volume x (fun i => (F i).projected x)) := by
  apply regular_of_cover hn
  intro x _
  refine ⟨_,regular_derivative hn (normal x),?_,?_⟩
  · rw [normal_deriv]; exact one_ne_zero
  apply (regular_frame_det hn F (normal x)).congr
  intro y _
  rw [volume_frame,frame_det (fieldRows_tangent F y),mul_comm]

end MirrorPeriods.Index
