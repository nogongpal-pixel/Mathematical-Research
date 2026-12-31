module

public import MirrorPeriods.Sunset.Fourier
public import MirrorPeriods.Sunset.Central
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Product Haar measure and simultaneous rotation of several steps
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology
open Real

abbrev Angles (n : ℕ) := Fin n → Phase

abbrev torus (n : ℕ) : Measure (Angles n) := Measure.pi (fun _ => angular)

def walk {n : ℕ} (x : Angles n) := ∑ i, step (x i)

def height {n : ℕ} (x : Angles n) := ‖walk x‖ ^ 2

def scaled {n : ℕ} (x : Angles n) := height x / (n:ℝ)^2

def moment (n m : ℕ) := ∫ x, scaled x ^ m ∂torus n

variable {n : ℕ}

@[fun_prop] theorem continuous_walk : Continuous (walk (n := n)) := by
  unfold walk
  fun_prop

@[fun_prop] theorem continuous_height : Continuous (height (n := n)) := continuous_walk.norm.pow _

@[fun_prop] theorem continuous_scaled : Continuous (scaled (n := n)) :=
  continuous_height.div_const _

theorem scaled_nn (x : Angles n) : 0 ≤ scaled x :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem height_bound (x : Angles n) : height x ≤ (n:ℝ)^2 := by
  refine pow_le_pow_left₀ (norm_nonneg (walk x)) ((norm_sum_le _ _).trans ?_) _
  simp [norm_step]

theorem scaled_le (x : Angles n) : scaled x ≤ 1 :=
  div_le_one_of_le₀ (height_bound x) (sq_nonneg _)

theorem moment_nn (n m : ℕ) : 0 ≤ moment n m :=
  integral_nonneg fun x => pow_nonneg (scaled_nn x) m

theorem int_torus {E : Type*} [NormedAddCommGroup E] {f : Angles n → E} (hf : Continuous f) :
    Integrable f (torus n) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem average_shift {f : Angles n → ℝ} {G : Phase → Angles n → ℝ}
    (offset : Phase → Angles n) (hc : Continuous (Function.uncurry G))
    (he : ∀ t x, f (offset t + x) = G t x) :
    (∫ x, f x ∂torus n) = ∫ x, ∫ t, G t x ∂angular ∂torus n := by
  rw [← integral_integral_swap_of_hasCompactSupport hc (.of_compactSpace _)]
  simp [← he, integral_add_left_eq_self]

theorem rotate_group (m : ℕ) {A B : Angles n → ℂ} {C : Angles n → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) (offset : Phase → Angles n)
    (he : ∀ t x, ‖A (offset t + x) + B (offset t + x)‖^(2*m) * C (offset t + x) =
      ‖step t * A x + B x‖^(2*m) * C x) :
    (∫ x, ‖A x + B x‖^(2*m) * C x ∂torus n) =
    ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 *
      ∫ x, ‖A x‖^(2*k) * ‖B x‖^(2*(m-k)) * C x ∂torus n := by
  rw [average_shift (G := fun t x => ‖step t * A x + B x‖^(2*m) * C x) offset _ he]
  · simp only [integral_mul_const, rotated, sum_mul]
    rw [integral_finsetSum]
    · simp only [mul_assoc, integral_const_mul]
    · exact fun _ _ => int_torus (by fun_prop)
  · fun_prop

def pair {n : ℕ} (i j : Fin n) (x : Angles n) := step (x i) + step (x j)

@[fun_prop] theorem continuous_pair (i j : Fin n) : Continuous (pair i j) := by
  unfold pair
  fun_prop

def shiftOne (i : Fin n) (t : Phase) : Angles n := fun l => if i = l then t else 0

theorem pair_integral (m : ℕ) (i j : Fin n) (hij : i ≠ j)
    {C : Angles n → ℝ} (hc : Continuous C)
    (hs : ∀ t x, C (shiftOne i t + x) = C x) :
    (∫ x, ‖pair i j x‖^(2*m) * C x ∂torus n) =
    ((2*m).choose m : ℝ) * ∫ x, C x ∂torus n := by
  have h := rotate_group m (continuous_step.comp (continuous_apply i))
    (continuous_step.comp (continuous_apply j)) hc (shiftOne i)
  refine (h ?_).trans ?_
  · simp [hs, shiftOne, hij, step_add]
  · simp only [Function.comp_apply, norm_step, one_pow, one_mul, ← sum_mul, ← Nat.cast_pow,
      ← Nat.cast_sum, Nat.sum_range_choose_sq]

theorem pair_product (k l : ℕ) :
    (∫ x, ‖pair 0 1 x‖^(2*k) * ‖pair 2 3 x‖^(2*l) ∂torus 4) =
    ((2*k).choose k : ℝ) * ((2*l).choose l : ℝ) := by
  rw [pair_integral (C := fun x : Angles 4 => ‖pair 2 3 x‖^(2*l)) k 0 1 zero_ne_one]
  · have h := pair_integral l 2 3 (by decide)
      (continuous_const (y := (1:ℝ)) (X := Angles 4)) (fun _ _ => rfl)
    simpa using congrArg (((2*k).choose k : ℝ) * ·) h
  · fun_prop
  · norm_num [pair, shiftOne]

theorem walk_four (x : Angles 4) : walk x = pair 0 1 x + pair 2 3 x := by
  simp [walk, pair, Fin.sum_univ_succ, add_assoc]

theorem integral_height_four (m : ℕ) :
    (∫ x, height x ^ m ∂torus 4) =
      ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 *
       (((2*k).choose k : ℝ) * ((2*(m-k)).choose (m-k) : ℝ)) := by
  let sh (t : Phase) : Angles 4 := fun i => if i = 0 ∨ i = 1 then t else 0
  have h := rotate_group m (continuous_pair 0 1) (continuous_pair 2 3)
    (continuous_const (y := (1:ℝ))) sh
  simp only [height, walk_four, ← pow_mul, mul_one, pair_product] at h ⊢
  apply h
  norm_num [pair, sh, step_add, mul_add]

theorem moment_four (m : ℕ) : moment 4 m = domb m := by
  simp only [moment, scaled, div_pow, integral_div, integral_height_four, sum_div, domb,
    Nat.cast_ofNat]
  refine sum_congr rfl fun k hk => ?_
  rw [row, central, central, div_pow, div_mul_div_comm, div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le (mem_range_succ_iff.mp hk), ← pow_mul (2:ℝ) m, mul_comm m 2, pow_mul 2 2, ← mul_pow]
  norm_num

end MirrorPeriods.Sunset
