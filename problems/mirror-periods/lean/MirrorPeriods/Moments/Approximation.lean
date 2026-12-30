module

public import MirrorPeriods.Moments.Powers

/-!
# Finite rational approximants to a formal exponential
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

structure Approx (q : ℝ) (H P D : PS) : Prop where
  pos : Hausdorff P
  norm : constantCoeff P = 1
  zero : constantCoeff D = 0
  deriv : θ P = D * P
  squeeze : ∀ m, q^m * coeff m (θ H) ≤ coeff m D ∧ q^m * coeff m D ≤ coeff m (θ H)

variable {n : ℕ} {q : ℝ} {z w : ℕ → ℝ} {H : PS}

theorem coeff_residues (q : ℝ) (n : ℕ) (z w : ℕ → ℝ) (m : ℕ) :
    coeff m (θ (residues q n z w)) =
    ∑ j ∈ range n, (1-q)*w j*(z j)^m*m := by
  rw [coeff_θ, residues, map_sum, sum_mul]
  by_cases hm : m = 0
  · simp [hm]
  simp only [coeff_C_mul, map_sub, coeff_one, ite_eq_right hm, sub_zero, coeff_geo]

theorem coeff_trace (q : ℝ) (n : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    coeff m (traceSeries q w n) =
    ∑ j ∈ range n, ((q^j)^m - (shift q w j)^m) := by
  simp only [traceSeries, map_sum, map_sub, coeff_geo]

theorem residue_squeeze (hz : ∀ j < n, Gap q (z j) j) (hw : ∀ j < n, 0 ≤ w j ∧ w j ≤ 1)
    (m : ℕ) : q^m * coeff m (θ (residues q n z w)) ≤ coeff m (traceSeries q w n) ∧
      q^m * coeff m (traceSeries q w n) ≤ coeff m (θ (residues q n z w)) := by
  rw [coeff_residues, coeff_trace, mul_sum, mul_sum]
  exact ⟨sum_le_sum fun i hi => (atom_bounds (hz i (mem_range.mp hi)) (hw i (mem_range.mp hi)) m).1,
    sum_le_sum fun i hi => (atom_bounds (hz i (mem_range.mp hi)) (hw i (mem_range.mp hi)) m).2⟩

theorem Spectral.approx (h : Spectral q H) (hq : Inside q) :
    ∃ P D, Approx q H P D := by
  obtain ⟨n, z, w, hz, hw, rfl⟩ := h
  exact ⟨ladder q w n, traceSeries q w n, ladder_hausdorff hq hw, ladder_const _ _ _,
    by simp [traceSeries], ladder_θ _ _ _, residue_squeeze hz hw⟩

end MirrorPeriods.Moments
