module

public import MirrorPeriods.Walk.Corners

/-!
# Exact vertex set

The three linear functionals used here are the first two coordinates and
their complement to (A − B) times the height. On an upper corner, the three
values in some order are A, -B, 0. Their differences plus the height expose
the six upper vertices.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace MirrorPeriods.Walk

variable {n : ℕ}

theorem convex_tip (L : E →ₗ[ℝ] ℝ) (p : E) :
    Convex ℝ {y | y = p ∨ L y < L p} := by
  apply convex_iff_openSegment_subset.mpr
  rintro x (rfl | hx) y (rfl | hy) _ ⟨a, b, ha, hb, hab, rfl⟩
  · exact Or.inl (by rw [← add_smul, hab, one_smul])
  all_goals refine Or.inr ?_
  all_goals rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  all_goals conv_rhs => rw [← one_mul (L _), ← hab, add_mul]
  all_goals nlinarith

theorem unique_max {S : Set E} {p : E} (hp : p ∈ S) (L : E →ₗ[ℝ] ℝ)
    (h : ∀ y ∈ S, y = p ∨ L y < L p) :
    p ∈ (convexHull ℝ S).extremePoints ℝ := by
  have hu := convexHull_min (t := {y | y = p ∨ L y < L p}) (fun ⦃y⦄ hy => h y hy) (convex_tip L p)
  refine (convex_convexHull ℝ S).mem_extremePoints_iff_convex_sdiff.mpr
    ⟨subset_convexHull ℝ _ hp, ?_⟩
  have he : convexHull ℝ S \ {p} = convexHull ℝ S ∩ {y | L y < L p} := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun hy => ⟨fun hn => (hu hy).resolve_left hn,
      fun hl he => hl.ne (congrArg L he)⟩
  exact he.symm ▸ (convex_convexHull ℝ S).inter (convex_halfSpace_lt L.isLinear (L p))

def coord (b : Bits n) (i : Fin 3) : E →ₗ[ℝ] ℝ :=
  if i = 2 then ((A b : ℝ) - B b) • LinearMap.proj 2 - LinearMap.proj 0 - LinearMap.proj 1
  else LinearMap.proj i

theorem corner_height (b : Bits n) (j k : Fin 3) : corner b j k 2 = 1 := by
  simp [corner, vec, pin, dir]

theorem coord_corner (b : Bits n) (i j k : Fin 3) :
    coord b i (corner b j k) = (if j = i then (A b : ℝ) else 0) -
      (if k = i then (B b : ℝ) else 0) := by
  have hd (l : Fin 3) : coord b i (vec (dir l)) = (if l = i then 1 else 0) -
      (if i = 2 then 1 else 0) := by
    fin_cases i <;> fin_cases l <;> norm_num [coord, vec, dir]
  have hp : coord b i (vec pin) = if i = 2 then (A b : ℝ) - B b else 0 := by
    fin_cases i <;> norm_num [coord, vec, pin]
  simp only [corner, map_sub, map_add, map_smul, smul_eq_mul, hp, hd,
    mul_sub, mul_ite, mul_zero, mul_one]
  grind

theorem coord_bounds (b : Bits n) (i j k : Fin 3) :
    (-(B b : ℝ) ≤ coord b i (corner b j k) ∧ coord b i (corner b j k) ≤ (A b : ℝ)) ∧
    (coord b i (corner b j k) = A b → j = i) ∧
    (coord b i (corner b j k) = -(B b : ℝ) → k = i) := by
  have ha : 0 < (A b : ℝ) := by exact_mod_cast A_pos b
  have hb : 0 < (B b : ℝ) := by exact_mod_cast B_pos b
  grind [coord_corner]

def expose (b : Bits n) (j k : Fin 3) : E →ₗ[ℝ] ℝ :=
  coord b j - coord b k + LinearMap.proj 2

theorem extreme_upper (b : Bits n) {j k : Fin 3} (hjk : j ≠ k) :
    corner b j k ∈ (convexHull ℝ (corners b)).extremePoints ℝ := by
  refine unique_max ⟨j, k, hjk, Or.inl rfl⟩ (expose b j k) ?_
  have hm : expose b j k (corner b j k) = A b + (B b : ℝ) + 1 := by
    simp [expose, coord_corner, hjk, hjk.symm, corner_height]
  rintro y ⟨r, s, _, hy⟩
  obtain ⟨hj, ej, _⟩ := coord_bounds b j r s
  obtain ⟨hk, _, ek⟩ := coord_bounds b k r s
  rw [hm]
  rcases hy with rfl | rfl
  all_goals simp only [map_neg, expose, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, corner_height]
  all_goals grind

theorem extreme_neg (b : Bits n) {x : E}
    (h : x ∈ (convexHull ℝ (corners b)).extremePoints ℝ) :
    -x ∈ (convexHull ℝ (corners b)).extremePoints ℝ := by
  have ht := Set.mem_image_of_mem (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) h
  rw [image_extremePoints] at ht
  change -x ∈ ((fun y : E => -y) '' convexHull ℝ (corners b)).extremePoints ℝ at ht
  simpa only [Set.image_neg_eq_neg, ← convexHull_neg, neg_corners] using ht

theorem vertices (b : Bits n) : (newton (law b)).extremePoints ℝ = corners b := by
  rw [newton_corners]
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨j, k, h, rfl | rfl⟩
  exacts [extreme_upper b h, extreme_neg b (extreme_upper b h)]

end MirrorPeriods.Walk
