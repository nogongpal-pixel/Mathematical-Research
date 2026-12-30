module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The lattice data for a counterexample to Bleau–Sheridan A(2)

The index set is flattened in row order (2, 2, 2, 1).
We use the actual Minkowski sum of the four real convex hulls.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
open Set
namespace MirrorPeriods.BS

abbrev Lattice := Fin 4 → ℤ
abbrev Space := Fin 4 → ℝ
abbrev Index := Fin 7

def v : Index → Lattice :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0],
    ![0, 0, 1, 0], ![1, 1, -1, 0],
    ![-1, -1, 0, 1], ![-1, -1, 0, 0],
    ![0, 0, 0, -1]]

def realPoint (x : Lattice) : Space := fun i => x i

def triangle (x y : Space) := convexHull ℝ ({0, x, y} : Set Space)

def delta : Set Space :=
  triangle (realPoint (v 0)) (realPoint (v 1)) +
  triangle (realPoint (v 2)) (realPoint (v 3)) +
  triangle (realPoint (v 4)) (realPoint (v 5)) +
  convexHull ℝ ({0, realPoint (v 6)} : Set Space)

def IsFano (D : Set Space) : Prop :=
  0 ∈ interior D ∧ ∀ x : Lattice, realPoint x ∈ interior D → x = 0

private theorem coords {u v x : Space} (hx : x ∈ triangle u v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x = a • u + b • v := by
  rw [triangle, ← convexJoin_singleton_segment, mem_convexJoin] at hx
  obtain ⟨_, rfl : _ = (0 : Space), _, ⟨a, b, ha, hb, hab, rfl⟩, c, d, hc, hd, hcd, rfl⟩ := hx
  refine ⟨d * a, d * b, mul_nonneg hd ha, mul_nonneg hd hb, ?_, ?_⟩
  · nlinarith
  · simp [smul_add, mul_smul]

private theorem in_triangle (u v : Space) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • u + b • v ∈ triangle u v := by
  refine mem_convexHull_of_exists_fintype ![1 - (a + b), a, b] ![(0 : Space), u, v] ?_ ?_ ?_ ?_
  all_goals simp [Fin.forall_fin_succ, Fin.sum_univ_succ, ha, hb, sub_nonneg.mpr hab]

def strips (x : Space) : Prop :=
  |x 0 - x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 3| ≤ 1 ∧ |x 0 + x 1 + x 2| ≤ 2

theorem delta_subset {x : Space} (h : x ∈ delta) : strips x := by
  simp only [delta, Set.mem_add, convexHull_pair] at h
  obtain ⟨_, ⟨_, ⟨p, hp, q, hq, rfl⟩, r, hr, rfl⟩, _, ⟨w, t, hw, ht, hwt, rfl⟩, rfl⟩ := h
  obtain ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨c, d, hc, hd, hcd, rfl⟩, ⟨u, s, hu, hs, hus, rfl⟩⟩ :=
    And.intro (coords hp) (And.intro (coords hq) (coords hr))
  norm_num [strips, v, realPoint, abs_le]
  grind

/-- The point with all seven barycentric parameters equal to 1/4 maps to zero.
Vary parameters 1, 2, 3, 7 to obtain an open neighbourhood. -/
theorem zero_interior : (0 : Space) ∈ interior delta := by
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨1 / 4, by norm_num, fun x hx => ?_⟩)
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (show (0:ℝ) < 1 / 4 by norm_num),
    Real.norm_eq_abs, abs_lt] at hx
  refine Set.mem_add.mpr ⟨_, Set.mem_add.mpr ⟨_, Set.mem_add.mpr
    ⟨_, in_triangle _ _ (a := 1 / 4 + x 0) (b := 1 / 4 + x 1) ?_ ?_ ?_,
      _, in_triangle _ _ (a := 1 / 4 + x 2) (b := 1 / 4) ?_ ?_ ?_, rfl⟩,
    _, in_triangle _ _ (a := 1 / 4) (b := 1 / 4) ?_ ?_ ?_, rfl⟩,
    (1 / 4 - x 3) • realPoint (v 6), ?_, ?_⟩
  all_goals try linarith [hx 0, hx 1, hx 2]
  · rw [convexHull_pair]
    refine ⟨3 / 4 + x 3, 1 / 4 - x 3, ?_, ?_, ?_, ?_⟩
    all_goals try linarith [hx 3]
    simp
  norm_num [funext_iff, Fin.forall_fin_succ, realPoint, v]
  grind

theorem unique_interior (x : Lattice) (h : realPoint x ∈ interior delta) : x = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have line : ∀ t : ℝ, |t| < ε →
      strips (realPoint x + ![t, 0, t, t]) := by
    refine fun t ht => delta_subset (hball ?_)
    simp [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε, Fin.forall_fin_succ, ht, hε]
  have ht := (abs_of_pos (half_pos hε)).trans_lt (half_lt_self hε)
  have both := And.intro (line _ ht) (line _ ((abs_neg _).trans_lt ht))
  simp [strips, realPoint, abs_le] at both
  have strict : (-(1:ℝ) < (x 0:ℝ) - x 1 ∧ (x 0:ℝ) - x 1 < 1) ∧
      (-(1:ℝ) < x 2 ∧ (x 2:ℝ) < 1) ∧ (-(1:ℝ) < x 3 ∧ (x 3:ℝ) < 1) ∧
      -(2:ℝ) < (x 0:ℝ) + x 1 + x 2 ∧ (x 0:ℝ) + x 1 + x 2 < 2 := by
    grind
  norm_cast at strict
  simp only [funext_iff, Pi.zero_apply, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0
  omega

theorem fano : IsFano delta := ⟨zero_interior, unique_interior⟩

/-- The seven given vectors generate the specified lattice, with no replacement by a sublattice. -/
theorem spans (x : Lattice) : ∃ k : Index → ℤ, ∑ i, k i • v i = x := by
  refine ⟨![x 0, x 1, x 2, 0, 0, 0, -(x 3)], ?_⟩
  simp [Fin.sum_univ_succ, funext_iff, Fin.forall_fin_succ, v]

theorem distinct_nonzero : (∀ i j : Index, v i = v j → i = j) ∧ (∀ i, v i ≠ 0) := by
  decide

end MirrorPeriods.BS
