module

public import MirrorPeriods.Moments.Transform

/-!
# A finite log-concave grid has a bounded pole representation
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def mixed (q : ℝ) (F M : PS) :=
  C (1-q) * (C (constantCoeff M / constantCoeff F) - M * F⁻¹)

def residues (q : ℝ) (n : ℕ) (z w : ℕ → ℝ) : PS :=
  ∑ j ∈ range n, C ((1-q)*w j) * (geo (z j) - 1)

def Spectral (q : ℝ) (H : PS) : Prop :=
  ∃ (n : ℕ) (z w : ℕ → ℝ), (∀ j < n, Gap q (z j) j) ∧
    (∀ j < n, 0 ≤ w j ∧ w j ≤ 1) ∧ H = residues q n z w

variable {p u : ℕ → ℝ} {n : ℕ} {q : ℝ}

theorem mixed_eq (q : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    mixed q (transform p n q 1) (transform p n q height) =
      C (1-q) * (C (slope p n 1) - transform p n q height * (transform p n q 1)⁻¹) := by
  rw [mixed, const_transform, const_transform, dot_flip _ _ height, slope]

theorem Poles.decompose (hp : Ratios p) (hu : Poles p n q u) :
    transform p n q height = C (slope p n 1) * transform p n q 1 +
      ∑ j ∈ range n, C (slope p n (kernel q (u j))) * transform p n q (kernel q (u j)) := by
  simp only [transform, Pi.one_apply, mul_one, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [height, hu.expand hp (Nat.le_of_lt_succ (mem_range.mp hi)), mul_add, map_add, add_mul,
    mul_sum, map_sum, sum_mul]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)
  all_goals simp only [map_mul, mul_left_comm, mul_comm, mul_assoc]

theorem Poles.divide (hp : Ratios p) (hu : Poles p n q u) :
    transform p n q height * (transform p n q 1)⁻¹ =
    C (slope p n 1) +
      ∑ j ∈ range n, C (slope p n (kernel q (u j))) * (1 - geo (u j)) := by
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (const_transform_pos hp n q).ne', hu.decompose hp, add_mul, sum_mul]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j hj => ?_)
  rw [transform_kernel (hu.gap j (mem_range.mp hj)) (hu.zero j (mem_range.mp hj)), mul_assoc]

theorem spectral (hp : Ratios p) (hq : Inside q) (n : ℕ) :
    Spectral q (mixed q (transform p n q 1) (transform p n q height)) := by
  obtain ⟨u, hu⟩ := poles_exist hp hq n
  refine ⟨n, u, fun j => slope p n (kernel q (u j)), hu.gap,
    fun j hj => slope_bounds hp (hu.gap j hj) hj (hu.zero j hj), ?_⟩
  rw [mixed_eq, hu.divide hp, ← sub_sub, sub_self, zero_sub, ← sum_neg_distrib, mul_sum, residues]
  exact sum_congr rfl fun j _ => by rw [← mul_neg, neg_sub, ← mul_assoc, ← map_mul]

end MirrorPeriods.Moments
