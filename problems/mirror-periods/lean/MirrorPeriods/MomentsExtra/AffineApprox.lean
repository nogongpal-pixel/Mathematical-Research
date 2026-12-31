module

public import MirrorPeriods.MomentsExtra.Observable
public import MirrorPeriods.MomentsExtra.Ladder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Affine fractions on the logistic mesh give Hausdorff approximants
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open PowerSeries.WithPiTopology


def centerQuot (F M : PS) := C (constantCoeff (M * F⁻¹)) - M * F⁻¹

@[simp] theorem centerQuot_zero (F M : PS) : constantCoeff (centerQuot F M) = 0 := by
  simp [centerQuot]

variable {p u : ℕ → ℝ} {q c t x y : ℝ} {n : ℕ}

theorem Poles.affine_center (hp : Ratios p) (hu : Poles p n q u) (hq : Inside q)
    (hc : 0 < c) (f : ℕ → ℝ) :
    centerQuot (affineTransform c q p n 1) (affineTransform c q p n f) =
    poleSum (fun j => node c (u j))
      (fun j => projection p n f (kernel q (u j)) * damp c (u j)) n := by
  rw [centerQuot, hu.affine_div hp hq hc]
  simp only [map_add, map_sub, map_mul, map_sum, constantCoeff_C, map_one,
    affineGeo, const_geo, mul_one, add_sub_add_left_eq_sub, ← sum_sub_distrib, poleSum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem node_strict (hc : 0 < c) (hx : 0 < x) (h : x < y) :
    node c x < node c y := by
  have hy := hx.trans h
  rw [node, node, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h hc]

theorem node_step (hc : 0 < c) (hq : Inside q) (i : ℕ) :
    node c (q^(i+1)) =
      node c (q^i) * (1 - (1-q) * damp c (q^(i+1))) := by
  have hq' := hq.pos
  rw [node, node, damp, pow_succ]
  field_simp
  ring

theorem node_mesh (hc : 0 < c) (hq : Inside q) :
    Mesh q (fun i => node c (q^i)) := by
  have hq' := hq.pos
  have hn (i : ℕ) : 0 < node c (q^i) := by
    simpa only [node] using div_pos (mul_pos hc (pow_pos hq' i))
      (add_pos one_pos (mul_pos hc (pow_pos hq' i)))
  refine ⟨hq, ?_, hn, fun i => node_strict hc (pow_pos hq' _)
    (pow_right_strictAnti₀ hq' hq.lt (Nat.lt_succ_self i)), fun i => ?_⟩
  · simp [node, div_le_one (by positivity : 0 < 1+c)]
  rw [node_step hc hq, mul_comm q]
  refine mul_le_mul_of_nonneg_left (le_sub_comm.mpr ?_) (hn i).le
  exact mul_le_of_le_one_right hq.sub.le (div_le_one_of_le₀
    (le_add_of_nonneg_right (by positivity)) (by positivity))

theorem affine_approx (hp : Ratios p) (hq : Inside q) (hc : 0 < c) (n : ℕ) {f : ℕ → ℝ}
    (hf : ∀ i, f i ≤ f (i+1) ∧ f (i+1) - f i ≤ 1-q) :
    ∃ P D, Approx q (centerQuot (affineTransform c q p n 1) (affineTransform c q p n f)) P D := by
  obtain ⟨u, hu⟩ := poles_exist hp hq n
  rw [hu.affine_center hp hq hc]
  refine (node_mesh hc hq).approx (fun j hj => ⟨(node_strict hc (pow_pos hq.pos (j+1))
    (hu.gap j hj).lo).le, (node_strict hc (hu.gap j hj).pos (hu.gap j hj).hi).le⟩) ?_
  intro i hi
  have hw := projection_bounds hp (hu.gap i hi) (hu.zero i hi) hi hf
  have hx := (hu.gap i hi).pos
  have ht : 0 ≤ damp c (u i) := one_div_nonneg.mpr (by positivity)
  refine ⟨mul_nonneg hw.1 ht, ?_⟩
  rw [node_step hc hq]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul hw.2 ?_ ht hq.sub.le) _)
    ((node_mesh hc hq).pos i).le
  exact one_div_le_one_div_of_le (add_pos one_pos (mul_pos hc (pow_pos hq.pos _)))
    (add_le_add_right (mul_le_mul_of_nonneg_left (hu.gap i hi).lo.le hc.le) _)

variable {ι : Type*} {l : Filter ι} {F M : ι → PS} {a b : PS}

theorem lim_centerQuot (hf : Tendsto F l (𝓝 a)) (hm : Tendsto M l (𝓝 b))
    (hne : constantCoeff a ≠ 0) :
    Tendsto (fun i => centerQuot (F i) (M i)) l (𝓝 (centerQuot a b)) :=
  (lim_C (lim_const (lim_division hm hf hne))).sub (lim_division hm hf hne)

theorem lim_affine [l.NeBot] {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 1)) (hf : Tendsto F l (𝓝 a)) (hm : Tendsto M l (𝓝 b))
    (hne : constantCoeff a ≠ 0)
    (hh : ∀ i, Inside (r i) ∧ ∃ P D, Approx (r i) (centerQuot (F i) (M i)) P D) :
    Hausdorff (exponential (centerQuot a b)) := by
  choose P D hd using fun i => (hh i).2
  have ht := lim_trace (B := P) (D := D) hr (lim_centerQuot hf hm hne)
    (Eventually.of_forall fun i => ⟨(hh i).1, hd i⟩)
  exact lim_hausdorff (lim_solution (solves_exp (centerQuot_zero a b))
    (Eventually.of_forall fun i => ⟨(hd i).norm, (hd i).zero, (hd i).deriv⟩) ht)
    (Eventually.of_forall fun i => (hd i).pos)

theorem lim_center_exp [l.NeBot]
    (hf : Tendsto F l (𝓝 a)) (hm : Tendsto M l (𝓝 b)) (hne : constantCoeff a ≠ 0)
    (hh : ∀ᶠ i in l, Hausdorff (exponential (centerQuot (F i) (M i)))) :
    Hausdorff (exponential (centerQuot a b)) :=
  lim_hausdorff (lim_solution (solves_exp (centerQuot_zero a b))
    (Eventually.of_forall fun i => solves_exp (centerQuot_zero (F i) (M i)))
    (lim_θ (lim_centerQuot hf hm hne))) hh

end MirrorPeriods.Moments
