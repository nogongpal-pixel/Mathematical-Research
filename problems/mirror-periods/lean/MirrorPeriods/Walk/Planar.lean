module

public import MirrorPeriods.Walk.Conclusion

/-!
# The horizontal one-variable observation
-/

@[expose] public section
noncomputable section

namespace MirrorPeriods.Walk.Planar

/-- Reflecting a collection of factors is encoded by the sign of s.
The two sets give horizontal exponents of the unreflected and reflected groups. -/
def support (U V : Set ℝ) (s : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ x ∈ U, ∃ y ∈ V, ∃ z : ℝ, (z = 1 ∨ z = -1) ∧ p = ((x + s*y)*z,z)}

def shear (c : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + c*p.2,p.2)
  invFun p := (p.1 - c*p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    ext <;> simp
    ring
  map_smul' r p := by
    ext <;> simp
    ring

variable {U V : Set ℝ} {m M : ℝ}

theorem filled (s : ℝ) (hm : IsLeast V m) (hM : IsGreatest V M)
    {x y z : ℝ} (hx : x ∈ U) (hy : y ∈ Set.Icc m M) (hz : z = 1 ∨ z = -1) :
    ((x + s*y)*z,z) ∈ convexHull ℝ (support U V s) := by
  rw [← segment_eq_Icc (hm.2 hM.1)] at hy
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hy
  have h (w : ℝ) (hw : w ∈ V) : ((x + s*w)*z,z) ∈ convexHull ℝ (support U V s) :=
    subset_convexHull ℝ _ ⟨x,hx,w,hw,z,hz,rfl⟩
  convert (convex_convexHull ℝ _ (h _ hm.1) (h _ hM.1) ha hb hab) using 1
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination -x*z*hab
  linear_combination -z*hab

theorem shear_subset (s : ℝ) (hm : IsLeast V m) (hM : IsGreatest V M) :
    shear (-s*(m+M)) '' convexHull ℝ (support U V s) ⊆ convexHull ℝ (support U V (-s)) := by
  have hi : IsLinearMap ℝ (shear (-s*(m+M))) := (shear _).toLinearMap.isLinear
  rw [hi.image_convexHull]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨_,⟨x,hx,y,hy,z,hz,rfl⟩,rfl⟩
  have hc : m+M-y ∈ Set.Icc m M := ⟨by linarith [hM.2 hy],by linarith [hm.2 hy]⟩
  convert filled (-s) hm hM hx hc hz using 1
  change ((x+s*y)*z + -s*(m+M)*z,z) = _
  congr 1
  ring

/-- With one horizontal direction, factor reflection induces a linear equivalence. -/
theorem planar_shear (U V : Set ℝ) (hv : V.Finite) (hn : V.Nonempty) :
    ∃ e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ), e '' convexHull ℝ (support U V 1) =
      convexHull ℝ (support U V (-1)) := by
  obtain ⟨m,hm,hmi⟩ := V.exists_min_image id hv hn
  obtain ⟨M,hM,hMa⟩ := V.exists_max_image id hv hn
  have hl : IsLeast V m := ⟨hm,fun _ hy => hmi _ hy⟩
  have hu : IsGreatest V M := ⟨hM,fun _ hy => hMa _ hy⟩
  refine ⟨shear (-(1:ℝ)*(m+M)),Set.Subset.antisymm (shear_subset 1 hl hu) ?_⟩
  intro y hy
  refine ⟨shear (-(-1)*(m+M)) y, ?_, ?_⟩
  · simpa only [neg_neg] using (shear_subset (-1) hl hu (Set.mem_image_of_mem _ hy))
  change (y.1 + -(-1)*(m+M)*y.2 + -1*(m+M)*y.2,y.2) = y
  ext <;> simp
  ring

end MirrorPeriods.Walk.Planar

