module

public import MirrorPeriods.Walk.Polynomial
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

/-!
# Newton polytopes in real space

We exhibit a neighborhood of zero inside each Newton polytope using the
three lattice generators and their negatives.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk

abbrev E := Fin 3 → ℝ

def vec : Z →+ E where
  toFun x := fun i => x i
  map_zero' := funext fun _ => Int.cast_zero
  map_add' _ _ := funext fun _ => Int.cast_add _ _

def newton (P : Poly) := convexHull ℝ (vec '' (P.coeff.support : Set Z))

variable {n : ℕ}

theorem lattice_mem (b : Bits n) {x : Z} (h : x ∈ Set.range (step b)) :
    vec x ∈ newton (law b) := by
  rw [newton, support_set]
  exact subset_convexHull ℝ _ ⟨x, h, rfl⟩

def base (l : Fin 3) := vec (pin - dir l)

theorem segment_mem (b : Bits n) (l : Fin 3) {t : ℝ} (ht : |t| ≤ 1) :
    t • base l ∈ newton (law b) := by
  have h := lattice_mem b (neg_mem (basic_mem b l))
  rw [map_neg] at h
  apply (convex_convexHull ℝ _).segment_subset (lattice_mem b (basic_mem b l)) h
  refine ⟨(1+t)/2, (1-t)/2, by linarith [(abs_le.mp ht).1],
    by linarith [(abs_le.mp ht).2], by ring, ?_⟩
  unfold base
  module

def scale (x : E) : E := ![-3*x 0, -3*x 1, 3*(x 0+x 1+x 2)]

theorem scale_small {x : E} (hx : ‖x‖ < 1/9) (l : Fin 3) : |scale x l| ≤ 1 := by
  have h (i : Fin 3) := (norm_le_pi_norm x i).trans hx.le
  simp only [Real.norm_eq_abs, abs_le] at h ⊢
  fin_cases l
  all_goals norm_num [scale]
  all_goals constructor <;> linarith [h 0, h 1, h 2]

theorem scale_reconstruct (x : E) :
    ∑ l, (1/3 : ℝ) • (scale x l • base l) = x := by
  funext l
  fin_cases l
  all_goals norm_num [Fin.sum_univ_succ, scale, base, vec, pin, dir, Matrix.vecHead, Matrix.vecTail]
  all_goals ring

theorem interior_zero (b : Bits n) : (0 : E) ∈ interior (newton (law b)) := by
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1/9, by norm_num, ?_⟩)
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [← scale_reconstruct x]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num)
    (by norm_num) (fun l _ => segment_mem b l (scale_small hx l))

end MirrorPeriods.Walk
