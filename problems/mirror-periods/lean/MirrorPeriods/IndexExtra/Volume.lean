module

public import MirrorPeriods.IndexExtra.Tangent

/-!
# The weighted residue as an alternating form on the projective tangent space
-/

@[expose] public section
namespace MirrorPeriods.Index

open Matrix

variable {n : ℕ}

noncomputable def argRows (v : Arg n → Ambient n) : Rows n :=
  Matrix.of fun i : Coord n =>
    if h : i ≠ eulerRow n ∧ i ≠ normalRow n then v ⟨i,h⟩ else 0

theorem argRows_apply (v : Arg n → Ambient n) (i : Arg n) : argRows v i.val = v i := by
  funext j
  simp only [argRows,Matrix.of_apply,dite_eq_left i.property]

theorem frame_args (x : Cone n) (v : Arg n → Ambient n) (i : Arg n) :
    frame x (argRows v) (normal x) i.val = v i := by
  rw [frame_other _ _ _ i.property.1 i.property.2,argRows_apply]

theorem frame_update [DecidableEq (Arg n)] (x : Cone n) (v : Arg n → Ambient n)
    (i : Arg n) (u : Ambient n) :
    frame x (argRows (Function.update v i u)) (normal x) =
      (frame x (argRows v) (normal x)).updateRow i.val u := by
  ext j k
  by_cases h : j=i.val
  · subst j; rw [frame_args,Function.update_self,Matrix.updateRow_self]
  rw [updateRow_ne h]
  by_cases he : j=eulerRow n
  · subst j; rw [frame_euler,frame_euler]
  by_cases hn : j=normalRow n
  · subst j; rw [frame_normal,frame_normal]
  let j' : Arg n := ⟨j,he,hn⟩
  have hj : j' ≠ i := fun heq => h (congrArg Subtype.val heq)
  rw [frame_args _ _ j',frame_args _ _ j',Function.update_of_ne hj]

noncomputable def ambientVolume (x : Cone n) : AlternatingMap ℂ (Ambient n) ℂ (Arg n) where
  toFun v := residue x (argRows v)
  map_update_add' := by
    intro _ v i a b
    simp only [residue,frame_update,det_updateRow_add]
  map_update_smul' := by
    intro _ v i c a
    simp only [residue,frame_update,det_updateRow_smul,smul_eq_mul]
  map_eq_zero_of_eq' := by
    intro v i j he hne
    apply det_zero_of_row_eq (show i.val ≠ j.val from fun h => hne (Subtype.ext h))
    rw [frame_args,frame_args,he]

/-- Lift each projective tangent argument to the affine tangent kernel.
The value is proved independent of these lifts below. -/
noncomputable def volume (x : Cone n) :
    AlternatingMap ℂ (ProjectiveTangent x) ℂ (Arg n) :=
  (ambientVolume x).compLinearMap ((tangentAt x).subtype.comp (tangentLift x))

theorem volume_value (x : Cone n) (v : Arg n → ProjectiveTangent x) :
    volume x v = residue x (argRows fun i => (tangentLift x (v i)).val) := rfl

theorem residue_args (x : Cone n) (A : Rows n) :
    residue x (argRows fun i : Arg n => A i.val) = residue x A := by
  apply congrArg Matrix.det
  ext i j
  by_cases he : i = eulerRow n
  · rw [he,frame_euler,frame_euler]
  by_cases hn : i = normalRow n
  · rw [hn,frame_normal,frame_normal]
  rw [frame_args _ _ (⟨i,he,hn⟩ : Arg n),frame_other _ _ _ he hn]

theorem arg_residue_lifts {x : Cone n} {u v : Arg n → Ambient n}
    (h : ∀ i, ∃ c : ℂ, v i = u i + c • eulerVector x.coord) :
    residue x (argRows v) = residue x (argRows u) := by
  apply residue_lifts
  intro i
  by_cases hi : i ≠ eulerRow n ∧ i ≠ normalRow n
  · let j : Arg n := ⟨i,hi⟩
    rw [argRows_apply _ j,argRows_apply _ j]
    exact h j
  refine ⟨0,?_⟩
  funext k; simp [argRows,hi]

variable {x : Cone n} {A : Rows n}

noncomputable def tangentArgs (h : TangentRows x A) : Arg n → ProjectiveTangent x :=
  fun i => (vertical x).mkQ ⟨A i.val,h i.val⟩

theorem volume_from_rows (h : TangentRows x A) :
    volume x (tangentArgs h) = residue x A := by
  rw [volume_value,← residue_args x A]
  apply arg_residue_lifts
  intro i
  exact tangent_lifts _ ⟨A i.val,h i.val⟩ (tangentLift_right x (tangentArgs h i))

theorem volume_nonzero (x : Cone n) : volume x ≠ 0 := by
  obtain ⟨A,h,hne⟩ := residue_nonzero x
  intro hz
  apply hne
  rw [← volume_from_rows h,hz]; rfl

theorem args_surjective (x : Cone n) (v : Arg n → ProjectiveTangent x) :
    ∃ A : Rows n, ∃ h : TangentRows x A, tangentArgs h = v := by
  let A := argRows (fun i => (tangentLift x (v i)).val)
  have h (i : Arg n) : A i.val = (tangentLift x (v i)).val := argRows_apply _ i
  have ht : TangentRows x A := by
    intro i
    by_cases hi : i ≠ eulerRow n ∧ i ≠ normalRow n
    · rw [h (⟨i,hi⟩ : Arg n)]; exact (tangentLift x _).property
    have h0 : A i = 0 := by funext j; simp [A,argRows,hi]
    rw [h0,map_zero]
  refine ⟨A,ht,?_⟩
  funext i
  have he : (⟨A i.val,ht i.val⟩ : tangentAt x) = tangentLift x (v i) := Subtype.ext (h i)
  rw [tangentArgs,he,tangentLift_right]

theorem volume_transform {f : Coord n → ℂˣ} {c : ℂˣ} {y : Cone n}
    (hf : Homogeneous f c) (hy : y.coord = translate f x.coord)
    (v : Arg n → ProjectiveTangent x) :
    (c:ℂ) * volume y (fun i => projectivePush hf hy (v i)) =
      (actionMatrix f).det * volume x v := by
  obtain ⟨A,h,rfl⟩ := args_surjective x v
  change (c:ℂ) * volume y (tangentArgs (h.translate hf hy)) = _
  rw [volume_from_rows,volume_from_rows,residue_transform h hf hy]

theorem volume_grading (x : Cone n) (z : ℂˣ) (v : Arg n → ProjectiveTangent x) :
    volume (z • x) (fun i => projectivePush (y := z • x)
      (scale_homogeneous n z) rfl (v i)) = volume x v := by
  have h := volume_transform (y := z • x) (scale_homogeneous n z) rfl v
  rw [scale_det] at h
  exact mul_left_cancel₀ (Units.ne_zero _) h

theorem volume_pullback (x : Cone n) (g : Diagonal n) (v : Arg n → ProjectiveTangent x) :
    volume (g • x) (fun i => projectivePush (y := g • x)
      (diag_homogeneous g) rfl (v i)) = (chi n (project n g):ℂ) * volume x v := by
  have h := volume_transform (y := g • x) (diag_homogeneous g) rfl v
  simpa only [Units.val_one,one_mul,diagonal_det] using h

end MirrorPeriods.Index
