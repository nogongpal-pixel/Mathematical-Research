import K3.Core

/-!
# Oscillation bound for functions with common approximate supports

On each facet, subdivide the segment from a to b into N steps. Compare u
forward and w backward. Adding the supporting slope divided by N to u - w
makes the slope contributions cancel between consecutive nodes. Only the
endpoint slopes remain. Two segments through a common vertex suffice for
arbitrary boundary points.
-/

open Posture

noncomputable section
namespace K3

namespace Segments

variable {a b : Boundary} {i : Fin 4} {N : ℕ}

private def node (ha : a i = 0) (hb : b i = 0) (N j : ℕ) : Boundary :=
  SimplexBoundary.mk _ (SimplexBoundary.lineMap_projIcc_mem_simplexBoundary ha hb (j / (N:ℝ)))

private theorem node_apply (ha : a i = 0) (hb : b i = 0)
    (hN : 0 < N) {j : ℕ} (hj : j ≤ N) (l : Fin 4) :
    node ha hb N j l = (1-j/(N:ℝ)) * a l + (j/(N:ℝ)) * b l := by
  have ht : (j/(N:ℝ)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity : 0 < (N:ℝ))).mpr (Nat.cast_le.mpr hj)⟩
  simp [node, Set.projIcc_of_mem zero_le_one ht, AffineMap.lineMap_apply_module]

private theorem node_first (ha : a i = 0) (hb : b i = 0) (hN : 0 < N) :
    node ha hb N 0 = a :=
  SimplexBoundary.ext fun l => by simp [node_apply ha hb hN (Nat.zero_le N)]

private theorem node_last (ha : a i = 0) (hb : b i = 0) (hN : 0 < N) :
    node ha hb N N = b :=
  SimplexBoundary.ext fun l => by
    simp [node_apply ha hb hN (le_refl _), div_self (by positivity : (N:ℝ) ≠ 0)]

private theorem node_pairing (ha : a i = 0) (hb : b i = 0) (hN : 0 < N)
    {j : ℕ} (hj : j ≤ N) (x : Ambient) :
    pairing x (node ha hb N j) =
      (1-j/(N:ℝ)) * pairing x a + (j/(N:ℝ)) * pairing x b := by
  simp only [pairing, node_apply ha hb hN hj, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pairing_step (ha : a i = 0) (hb : b i = 0) (hN : 0 < N)
    {j : ℕ} (hj : j < N) (x : Ambient) :
    pairing x (node ha hb N (j+1)) - pairing x (node ha hb N j) =
      (pairing x b - pairing x a) / N := by
  rw [node_pairing ha hb hN (Nat.succ_le_of_lt hj), node_pairing ha hb hN hj.le,
      Nat.cast_succ]
  ring

private theorem accumulate {g : ℕ → ℝ} {ε : ℝ}
    (h : ∀ j < N, g (j+1) - g j ≤ 2 * ε) :
    g N - g 0 ≤ 2 * (N:ℝ) * ε := by
  rw [← Finset.sum_range_sub g, show 2 * (N:ℝ) * ε = ∑ _j ∈ Finset.range N, 2 * ε by
    simp [mul_left_comm, mul_assoc]]
  exact Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)

variable {u w : Boundary → ℝ} {ε : ℝ} {x : Boundary → Ambient}

private theorem telescope (ha : a i = 0) (hb : b i = 0) (hN : 0 < N)
    (hu : ∀ y z, u z ≤ u y + (pairing (x y) z - pairing (x y) y) + ε)
    (hw : ∀ y z, w z ≤ w y + (pairing (x y) z - pairing (x y) y) + ε) :
    (u b - w b + (pairing (x b) b - pairing (x b) a) / N) -
    (u a - w a + (pairing (x a) b - pairing (x a) a) / N) ≤ 2 * (N:ℝ) * ε := by
  let p := node ha hb N
  let g := fun j => u (p j) - w (p j) +
    (pairing (x (p j)) b - pairing (x (p j)) a) / N
  have step : ∀ j < N, g (j+1) - g j ≤ 2 * ε := by
    intro j hj
    dsimp only [g, p]
    rw [← pairing_step ha hb hN hj, ← pairing_step ha hb hN hj]
    linarith only [hu (p j) (p (j+1)), hw (p (j+1)) (p j)]
  simpa only [g, p, node_first ha hb hN, node_last ha hb hN] using accumulate step

private theorem facet_bound (ha : a i = 0) (hb : b i = 0) (hN : 0 < N)
    (hu : ∀ y z, u z ≤ u y + (pairing (x y) z - pairing (x y) y) + ε)
    (hw : ∀ y z, w z ≤ w y + (pairing (x y) z - pairing (x y) y) + ε)
    (hx : ∀ y z, |pairing (x y) z| ≤ 2) :
    (u b - w b) - (u a - w a) ≤ 8 / (N:ℝ) + 2 * (N:ℝ) * ε := by
  have slope (y z t : Boundary) :
      (pairing (x y) z - pairing (x y) t) / N ≤ 4 / (N:ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [(abs_le.mp (hx y z)).2, (abs_le.mp (hx y t)).1]
  linear_combination telescope ha hb hN hu hw + slope a b a + slope b a b

private theorem across
    (hu : ∀ y z, u z ≤ u y + (pairing (x y) z - pairing (x y) y) + ε)
    (hw : ∀ y z, w z ≤ w y + (pairing (x y) z - pairing (x y) y) + ε)
    (hx : ∀ y z, |pairing (x y) z| ≤ 2)
    (hN : 0 < N) (y z : Boundary) :
    (u y - w y) - (u z - w z) ≤ 16 / (N:ℝ) + 4 * (N:ℝ) * ε := by
  obtain ⟨i, hi⟩ := y.exists_eq_zero
  obtain ⟨j, hj⟩ := z.exists_eq_zero
  obtain ⟨k, hki, hkj⟩ := Posture.exists_ne_ne (by decide) i j
  have hvi : SimplexBoundary.vertex k i = 0 := SimplexBoundary.vertex_mem_facet hki
  have hvj : SimplexBoundary.vertex k j = 0 := SimplexBoundary.vertex_mem_facet hkj
  linear_combination facet_bound hvi hi hN hu hw hx + facet_bound hj hvj hN hu hw hx

end Segments

/-- Two functions with common approximate supports vary from one another by
at most the sum of a mesh error and the accumulated support errors. -/
theorem common_support_oscillation {u w : Boundary → ℝ} {ε : ℝ}
    (hs : ∀ y : Boundary, ∃ x : Ambient,
      (∀ z, u z ≤ u y + (pairing x z - pairing x y) + ε) ∧
      (∀ z, w z ≤ w y + (pairing x z - pairing x y) + ε) ∧
      ∀ z, |pairing x z| ≤ 2)
    {N : ℕ} (hN : 0 < N) (y z : Boundary) :
    |(u y - w y) - (u z - w z)| ≤ 16 / (N:ℝ) + 4 * (N:ℝ) * ε := by
  choose x hu hw hx using hs
  exact abs_sub_le_iff.mpr ⟨Segments.across hu hw hx hN y z, Segments.across hu hw hx hN z y⟩

/-- The tolerance for the supports depends only on the target oscillation. -/
theorem common_support_tolerance {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u w : Boundary → ℝ,
      (∀ y : Boundary, ∃ x : Ambient,
        (∀ z, u z ≤ u y + (pairing x z - pairing x y) + ε) ∧
        (∀ z, w z ≤ w y + (pairing x z - pairing x y) + ε) ∧
        ∀ z, |pairing x z| ≤ 2) →
      ∀ y z, |(u y - w y) - (u z - w z)| ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (32 / δ)
  have hp : (0 : ℝ) < N := lt_trans (by positivity : 0 < 32 / δ) hN
  refine ⟨δ / (8 * (N:ℝ)), by positivity, fun u w hs y z =>
    (common_support_oscillation hs (Nat.cast_pos.mp hp) y z).trans ?_⟩
  field_simp
  linarith only [(div_lt_iff₀ hδ).mp hN]

end K3

#print axioms K3.common_support_oscillation
#print axioms K3.common_support_tolerance
