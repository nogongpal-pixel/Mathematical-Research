module

public import MirrorPeriods.Walk.Holding

/-!
# Affine invariance of the parallel-difference spectrum
-/

@[expose] public section
noncomputable section

namespace MirrorPeriods.Walk

variable {n : ℕ}

theorem affine_extreme (K : Set E) (e : E ≃ᵃ[ℝ] E) :
    e '' K.extremePoints ℝ ⊆ (e '' K).extremePoints ℝ := by
  have he : ∀ x y, e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    image_openSegment ℝ e.toAffineMap
  rintro _ ⟨x, hx, rfl⟩
  refine mem_extremePoints.mpr ⟨Set.mem_image_of_mem _ (mem_extremePoints.mp hx).1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
  rw [← he, e.injective.mem_set_image] at h
  obtain ⟨rfl,rfl⟩ := (mem_extremePoints.mp hx).2 _ ha _ hb h
  exact ⟨rfl,rfl⟩

theorem affine_sub (e : E ≃ᵃ[ℝ] E) (x y : E) :
    e.linear (x-y) = e x - e y := e.toAffineMap.linear_apply_vsub x y

theorem ratios_affine (K : Set E) (e : E ≃ᵃ[ℝ] E) : Ratios K ⊆ Ratios (e '' K) := by
  rintro r ⟨p, hp, q, hq, u, hu, v, hv, hne, h⟩
  have hm {x : E} (hx : x ∈ K.extremePoints ℝ) : e x ∈ (e '' K).extremePoints ℝ :=
    affine_extreme K e (Set.mem_image_of_mem e hx)
  refine ⟨_, hm hp, _, hm hq, _, hm hu, _, hm hv, e.injective.ne hne, ?_⟩
  rw [← affine_sub, h, map_smul, affine_sub]

theorem ratios_affine_eq (K : Set E) (e : E ≃ᵃ[ℝ] E) : Ratios (e '' K) = Ratios K := by
  refine Set.Subset.antisymm ?_ (ratios_affine K e)
  simpa [Set.image_image] using ratios_affine (e '' K) e.symm

def SameAffineShape (P Q : RealPoly) : Prop := ∃ e : E ≃ᵃ[ℝ] E, e '' body P = body Q

theorem affine_shape (b c : Bits n) : SameAffineShape (W b) (W c) ↔ b = c := by
  simp only [SameAffineShape, body_W]
  refine ⟨?_, fun h => h ▸ ⟨AffineEquiv.refl ℝ E, Set.image_id' _⟩⟩
  rintro ⟨e,h⟩
  apply ratio_injective
  apply (largest b).unique
  simpa only [← h, ratios_affine_eq] using largest c

theorem held_affine_shape (b c : Bits n) : SameAffineShape (held b) (held c) ↔ b = c := by
  simpa only [SameAffineShape,body_held] using affine_shape b c

end MirrorPeriods.Walk

