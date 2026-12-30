module

public import MirrorPeriods.Walk.Gap
public import MirrorPeriods.Walk.Count

/-!
# Shapes distinguished over the reals

The largest ratio of parallel nonzero differences of vertices is T/B.
For fixed n, it therefore recovers all n bits.
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Walk

variable {n : ℕ}

theorem ratios_map (K : Set E) (e : E ≃ₗ[ℝ] E) : Ratios K ⊆ Ratios (e '' K) := by
  rintro r ⟨p, hp, q, hq, u, hu, v, hv, hne, h⟩
  have hm {x : E} (hx : x ∈ K.extremePoints ℝ) : e x ∈ (e '' K).extremePoints ℝ :=
    image_extremePoints e K ▸ Set.mem_image_of_mem e hx
  refine ⟨_, hm hp, _, hm hq, _, hm hu, _, hm hv, e.injective.ne hne, ?_⟩
  rw [← map_sub, h, map_smul, map_sub]

theorem ratios_eq (K : Set E) (e : E ≃ₗ[ℝ] E) : Ratios (e '' K) = Ratios K := by
  refine Set.Subset.antisymm ?_ (ratios_map K e)
  simpa [Set.image_image] using ratios_map (e '' K) e.symm

def ratio (b : Bits n) : ℝ := (T n : ℝ) / B b

theorem ratio_mul (b : Bits n) : ratio b * (B b : ℝ) = T n :=
  div_mul_cancel₀ _ (show (B b : ℝ) ≠ 0 by exact_mod_cast (B_pos b).ne')

theorem ratio_gt_one (b : Bits n) : 1 < ratio b := by
  apply (one_lt_div (show 0 < (B b : ℝ) by exact_mod_cast B_pos b)).mpr
  exact_mod_cast (total b) ▸ (lt_add_of_pos_left (B b) (A_pos b))

theorem ratio_realized (b : Bits n) : ratio b ∈ Ratios (newton (law b)) := by
  have h (i j : Fin 3) (hij : i ≠ j) : corner b i j ∈ (newton (law b)).extremePoints ℝ :=
    (vertices b).symm ▸ (show corner b i j ∈ corners b from ⟨i, j, hij, Or.inl rfl⟩)
  refine ⟨_, h 0 2 (by decide), _, h 2 0 (by decide), _, h 1 2 (by decide),
    _, h 1 0 (by decide), fun he => (by decide : (2 : Fin 3) ≠ 0)
      (corner_inj b (by decide) he).2, ?_⟩
  simp only [corner, show dir 2 = 0 by decide, map_zero, smul_zero, sub_zero, add_zero,
    sub_sub_cancel, smul_smul, ratio_mul]
  rw [← total b, Int.cast_add]
  module

theorem largest (b : Bits n) : IsGreatest (Ratios (newton (law b))) (ratio b) := by
  refine ⟨ratio_realized b, fun r hr => ?_⟩
  rcases le_or_gt r 1 with h | h
  exacts [h.trans (ratio_gt_one b).le,
    (le_div_iff₀ (show 0 < (B b : ℝ) by exact_mod_cast B_pos b)).mpr (ratio_bound b h hr)]

theorem ratio_injective : Function.Injective (@ratio n) := by
  intro b c h
  refine B_injective (Int.cast_injective (α := ℝ) ?_)
  apply mul_left_cancel₀ (zero_lt_one.trans (ratio_gt_one b)).ne'
  rw [ratio_mul, h, ratio_mul]

/-- Real linear equivalence of the Newton polytopes determines the word. -/
theorem recover {b c : Bits n} (e : E ≃ₗ[ℝ] E)
    (h : e '' newton (law b) = newton (law c)) : b = c := by
  apply ratio_injective
  apply (largest b).unique
  simpa only [← h, ratios_eq] using largest c

end MirrorPeriods.Walk
