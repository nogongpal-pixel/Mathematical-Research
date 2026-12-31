module

public import MirrorPeriods.IndexExtra.Residue

/-!
# A nonvanishing local frame at every point
-/

@[expose] public section
namespace MirrorPeriods.Index

open Matrix Finset

variable {n : ℕ}

theorem expand_axes (v : Ambient n) : ∑ i, v i • axis i = v := by
  funext j
  simp [Finset.sum_apply,axis,Pi.single_apply]

theorem chart_indices (x : Cone n) :
    ∃ a b : Coord n, a ≠ b ∧ eulerVector x.coord a ≠ 0 ∧
      differential x.coord (axis b) ≠ 0 := by
  obtain ⟨b,hb⟩ : ∃ b, differential x.coord (axis b) ≠ 0 := by
    by_contra! h
    have h1 := normal_deriv x
    rw [← expand_axes (normal x),map_sum] at h1
    simp [map_smul,h] at h1
  by_contra! h
  have hh : eulerVector x.coord = eulerVector x.coord b • axis b := by
    funext i
    by_cases hi : i=b
    · subst i; simp [axis]
    have h0 : eulerVector x.coord i = 0 := by
      by_contra hi'; exact hb (h i b hi hi')
    simp [axis,hi,h0]
  have ht := euler_tangent x
  rw [hh,map_smul,smul_eq_mul] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right hb
  apply euler_nonzero x
  rw [hh,hz,zero_smul]

theorem chart_permutation {a b : Coord n} (h : a ≠ b) :
    ∃ σ : Equiv.Perm (Coord n), σ (eulerRow n) = a ∧ σ (normalRow n) = b := by
  let τ := Equiv.swap (eulerRow n) a
  have he : τ (eulerRow n) = a := Equiv.swap_apply_left _ _
  have hn : a ≠ τ (normalRow n) := by
    rw [← he]
    exact τ.injective.ne (rows_ne n)
  refine ⟨τ.trans (Equiv.swap (τ (normalRow n)) b),?_,?_⟩
  · rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hn h]
  rw [Equiv.trans_apply,Equiv.swap_apply_left]

noncomputable def chartRows (x : Cone n) (σ : Equiv.Perm (Coord n)) (b : Coord n) : Rows n :=
  Matrix.of fun i => axis (σ i) -
    (differential x.coord (axis (σ i)) / differential x.coord (axis b)) • axis b

variable {x : Cone n} {σ : Equiv.Perm (Coord n)} {a b : Coord n}

theorem chart_tangent (x : Cone n) (σ : Equiv.Perm (Coord n))
    (hb : differential x.coord (axis b) ≠ 0) : TangentRows x (chartRows x σ b) := by
  intro i
  change differential x.coord (axis (σ i) -
    (differential x.coord (axis (σ i)) / differential x.coord (axis b)) • axis b) = 0
  rw [map_sub,map_smul,smul_eq_mul]
  rw [div_mul_cancel₀ _ hb, sub_self]

theorem axis_dot (i : Coord n) (v : Ambient n) : axis i ⬝ᵥ v = v i := by
  rw [axis,single_dotProduct,one_mul]

theorem frame_kernel (ha : eulerVector x.coord a ≠ 0)
    (he : σ (eulerRow n) = a) (hn : σ (normalRow n) = b) (v : Ambient n)
    (hv : (frame x (chartRows x σ b) (axis b)).mulVec v = 0) : v = 0 := by
  have hrow (i : Coord n) : frame x (chartRows x σ b) (axis b) i ⬝ᵥ v = 0 := congrFun hv i
  have hb := hrow (normalRow n)
  rw [frame_normal,axis_dot] at hb
  have h0 (j : Coord n) (hj : j ≠ a) : v j = 0 := by
    obtain ⟨i,rfl⟩ := σ.surjective j
    have hi : i ≠ eulerRow n := fun h => hj (h ▸ he)
    by_cases hh : i = normalRow n
    · rw [hh,hn,hb]
    have h := hrow i
    rw [frame_other _ _ _ hi hh] at h
    change (axis (σ i) - (differential x.coord (axis (σ i)) /
      differential x.coord (axis b)) • axis b) ⬝ᵥ v = 0 at h
    simpa only [sub_dotProduct,axis_dot,smul_dotProduct,hb,smul_zero,sub_zero] using h
  have hu := hrow (eulerRow n)
  rw [frame_euler,dotProduct,sum_eq_single a (fun j _ hj => by rw [h0 j hj,mul_zero])
    (by simp)] at hu
  funext i
  by_cases hi : i=a
  · subst i; exact (mul_eq_zero.mp hu).resolve_left ha
  exact h0 i hi

theorem chart_nonsingular (ha : eulerVector x.coord a ≠ 0)
    (he : σ (eulerRow n) = a) (hn : σ (normalRow n) = b) :
    (frame x (chartRows x σ b) (axis b)).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro v w h
  apply sub_eq_zero.mp
  apply frame_kernel ha he hn
  rw [mulVec_sub,h,sub_self]

/-- At every nonzero point of the weighted hypersurface the residue evaluates
nontrivially on a tuple of tangent vectors. -/
theorem residue_nonzero (x : Cone n) :
    ∃ A : Rows n, TangentRows x A ∧ residue x A ≠ 0 := by
  obtain ⟨a,b,hab,ha,hb⟩ := chart_indices x
  obtain ⟨σ,he,hn⟩ := chart_permutation hab
  have ht := chart_tangent x σ hb
  refine ⟨chartRows x σ b,ht,?_⟩
  have hd := chart_nonsingular ha he hn
  rw [frame_det ht] at hd
  exact right_ne_zero_of_mul hd

end MirrorPeriods.Index
