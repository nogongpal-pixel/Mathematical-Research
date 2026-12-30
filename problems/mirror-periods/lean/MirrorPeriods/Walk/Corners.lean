module

public import MirrorPeriods.Walk.Hull

/-!
# Two hexagons suffice

In each layer the positive and negative digits can be averaged separately.
The upper polygon has six candidate vertices, indexed by ordered pairs of
distinct directions. The three diagonal pairs lie on segments between these.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Pointwise
namespace MirrorPeriods.Walk

variable {n : ℕ}

def corner (b : Bits n) (j k : Fin 3) : E :=
  vec pin + (A b : ℝ) • vec (dir j) - (B b : ℝ) • vec (dir k)

def corners (b : Bits n) : Set E :=
  {x | ∃ j k, j ≠ k ∧ (x = corner b j k ∨ x = -corner b j k)}

theorem corner_step (b : Bits n) (j k : Fin 3) :
    vec (top b (fun i => if flips b i then k else j)) = corner b j k := by
  have hw (i : Digits n) : weight b i • dir (if flips b i then k else j) =
      upper b i • dir j - lower b i • dir k := by
    cases h : flips b i <;> simp [upper, lower, weight, h]
  simp only [top, hw, sum_sub_distrib, ← sum_smul, map_add, map_sub, map_zsmul,
    corner, A, B, Int.cast_smul_eq_zsmul, add_sub_assoc]

theorem corners_mem (b : Bits n) : corners b ⊆ newton (law b) := by
  rintro x ⟨j, k, _, hx⟩
  have ht : top b (fun i => if flips b i then k else j) ∈ Set.range (step b) :=
    ⟨(true, fun i => if flips b i then k else j), rfl⟩
  rcases hx with rfl | rfl
  · simpa only [corner_step] using lattice_mem b ht
  · simpa only [map_neg, corner_step] using lattice_mem b (neg_mem ht)

theorem up_mem (b : Bits n) (j k : Fin 3) :
    corner b j k ∈ convexHull ℝ (corners b) := by
  have h (j k : Fin 3) (hne : j ≠ k) : corner b j k ∈ convexHull ℝ (corners b) :=
    subset_convexHull ℝ _ ⟨j, k, hne, Or.inl rfl⟩
  obtain rfl | hne := eq_or_ne j k
  case inr => exact h j k hne
  obtain ⟨l, hl⟩ := exists_ne j
  apply (convex_convexHull ℝ _).segment_subset (h j l hl.symm) (h l j hl)
  have ha : 0 < (A b : ℝ) := by exact_mod_cast A_pos b
  have hb : 0 < (B b : ℝ) := by exact_mod_cast B_pos b
  refine ⟨(A b : ℝ)/(A b+B b), (B b : ℝ)/(A b+B b), by positivity, by positivity,
    by rw [← add_div, div_self (add_pos ha hb).ne'], ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add,
    inv_smul_eq_iff₀ (add_pos ha hb).ne']
  unfold corner
  module

theorem average {I : Type} [Fintype I] {K : Set E} (hc : Convex ℝ K)
    (p : E) (u : I → E) (w : I → ℤ) {d : ℤ}
    (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = d) (hd : 0 < d)
    (h : ∀ i, p + (d : ℝ) • u i ∈ K) :
    p + (∑ i, (w i : ℝ) • u i) ∈ K := by
  have hs' : ∑ i, (w i : ℝ) = (d : ℝ) := by exact_mod_cast hs
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm := hc.centerMass_mem (t := univ) (w := fun i => (w i : ℝ))
    (z := fun i => p + (d : ℝ) • u i) (fun i _ => by exact_mod_cast hn i)
    (hs'.symm ▸ hd') (fun i _ => h i)
  simpa only [centerMass, hs', smul_add, sum_add_distrib, ← sum_smul, smul_comm _ (d : ℝ),
    ← Finset.smul_sum, smul_inv_smul₀ hd'.ne'] using hm

theorem top_decomp (b : Bits n) (c : Choice n) :
    vec (top b c) = vec pin + (∑ i, (lower b i : ℝ) • -vec (dir (c i))) +
      ∑ i, (upper b i : ℝ) • vec (dir (c i)) := by
  simp only [top, map_add, map_sub, map_sum, map_zsmul, weight_diff, sub_smul, Int.cast_smul_eq_zsmul,
    sum_sub_distrib, smul_neg, sum_neg_distrib]
  abel

theorem top_mem (b : Bits n) (c : Choice n) :
    vec (top b c) ∈ convexHull ℝ (corners b) := by
  rw [top_decomp]
  refine average (convex_convexHull ℝ _) _ (fun i => vec (dir (c i))) _
    (upper_nonneg b) rfl (A_pos b) (fun i => ?_)
  rw [add_right_comm]
  refine average (convex_convexHull ℝ _) _ (fun j => -vec (dir (c j))) _
    (lower_nonneg b) rfl (B_pos b) (fun j => ?_)
  simpa only [smul_neg, ← sub_eq_add_neg, corner, A, B] using up_mem b (c i) (c j)

theorem neg_corners (b : Bits n) : -(corners b) = corners b := by
  ext x
  simp [corners, neg_eq_iff_eq_neg, or_comm]

theorem newton_corners (b : Bits n) : newton (law b) = convexHull ℝ (corners b) := by
  refine Set.Subset.antisymm ?_ (convexHull_min (corners_mem b) (convex_convexHull ℝ _))
  rw [newton, support_set]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨_, ⟨⟨s, c⟩, rfl⟩, rfl⟩
  cases s
  · simpa [step, ← Set.mem_neg, ← convexHull_neg, neg_corners] using top_mem b c
  · exact top_mem b c

end MirrorPeriods.Walk
