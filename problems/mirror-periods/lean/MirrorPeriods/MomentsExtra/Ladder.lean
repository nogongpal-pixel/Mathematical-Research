module

public import MirrorPeriods.Moments.Signs

/-!
# Interlaced geometric fractions on a decreasing grid with bounded mesh
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology


def interleave (b w : ℕ → ℝ) (n : ℕ) : PS :=
  ∏ j ∈ range n, link (b j * (1 - w j)) (b j)

def interTrace (b w : ℕ → ℝ) (n : ℕ) : PS :=
  ∑ j ∈ range n, (geo (b j) - geo (b j * (1 - w j)))

def poleSum (z w : ℕ → ℝ) (n : ℕ) : PS :=
  ∑ j ∈ range n, C (w j) * (geo (z j) - 1)

structure Mesh (q : ℝ) (b : ℕ → ℝ) : Prop where
  grid : Inside q
  start : b 0 ≤ 1
  pos : ∀ i, 0 < b i
  dec : ∀ i, b (i+1) < b i
  step : ∀ i, q * b i ≤ b (i+1)

variable {q t : ℝ} {b w z : ℕ → ℝ} {n : ℕ}

theorem Mesh.hausdorff (hb : Mesh q b)
    (hw : ∀ j < n, 0 ≤ w j ∧ b (j+1) ≤ b j * (1 - w j)) (ht : 0 ≤ t) (ht' : t ≤ b n) :
    Hausdorff (geo t * interleave b w n) := by
  induction n generalizing t with
  | zero => simpa [interleave] using hausdorff_geo ht (ht'.trans hb.start)
  | succ n ih =>
  have hs := hw n (Nat.lt_succ_self n)
  have hl := ht'.trans_lt (hb.dec n)
  have hi := fun {x : ℝ} => ih (t := x) (fun i h => hw i (Nat.lt_succ_of_lt h))
  rw [interleave, prod_range_succ, mul_comm _ (link _ _), ← mul_assoc, split_link _ hl,
    add_mul, mul_assoc, mul_assoc]
  exact (hi (hb.pos n).le le_rfl).linear (hi ht hl.le)
    (div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right (hb.pos n).le (sub_le_self 1 hs.1)))
      (sub_nonneg.mpr hl.le))
    (div_nonneg (sub_nonneg.mpr (ht'.trans hs.2)) (sub_nonneg.mpr hl.le))

theorem Mesh.bound (hb : Mesh q b) {i : ℕ}
    (hz : b (i+1) ≤ z i ∧ z i ≤ b i) (hw : 0 ≤ w i ∧ b (i+1) ≤ b i * (1 - w i))
    (m : ℕ) :
    q^m * (w i * (z i)^m * m) ≤ (b i)^m - (b i * (1-w i))^m ∧
    q^m * ((b i)^m - (b i * (1-w i))^m) ≤ w i * (z i)^m * m := by
  have hc := (hb.pos (i+1)).le.trans hz.1
  have hp := power_bounds (mul_nonneg hb.grid.pos.le hc)
    ((mul_le_mul_of_nonneg_left hz.2 hb.grid.pos.le).trans ((hb.step i).trans hw.2))
    (mul_le_of_le_one_right (hb.pos i).le (sub_le_self 1 hw.1)) hw.1
    (by simp [mul_sub, mul_comm]) m
  constructor
  · simpa only [mul_pow, mul_left_comm, mul_assoc, mul_comm] using hp.1
  refine (mul_le_mul_of_nonneg_left hp.2 (pow_pos hb.grid.pos m).le).trans ?_
  simpa only [mul_pow, mul_left_comm, mul_assoc, mul_comm] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hb.grid.pos.le (hb.pos i).le)
        ((hb.step i).trans hz.1) m) hw.1) (Nat.cast_nonneg (α := ℝ) m)

theorem Mesh.approx (hb : Mesh q b)
    (hz : ∀ j < n, b (j+1) ≤ z j ∧ z j ≤ b j)
    (hw : ∀ j < n, 0 ≤ w j ∧ b (j+1) ≤ b j * (1 - w j)) :
    ∃ P D, Approx q (poleSum z w n) P D := by
  refine ⟨interleave b w n, interTrace b w n, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · intro m
    by_cases hm : m = 0
    · simp [hm, coeff_zero_eq_constantCoeff_apply, interTrace]
    simp only [coeff_θ, interTrace, poleSum, map_sum, map_sub, coeff_geo, coeff_C_mul,
      coeff_one, ite_eq_right hm, sub_zero, sum_mul, mul_sum]
    exact ⟨sum_le_sum fun i hi => (hb.bound (hz i (mem_range.mp hi))
        (hw i (mem_range.mp hi)) m).1,
      sum_le_sum fun i hi => (hb.bound (hz i (mem_range.mp hi))
        (hw i (mem_range.mp hi)) m).2⟩
  · simpa [geo_zero] using hb.hausdorff hw le_rfl (hb.pos n).le
  · simp [interleave]
  · simp [interTrace]
  clear hw hz
  induction n with
  | zero => simp [interleave, interTrace, θ_one]
  | succ n ih =>
  simp only [interleave, interTrace, prod_range_succ, sum_range_succ, θ_mul, θ_link] at ih ⊢
  rw [ih]
  ring

end MirrorPeriods.Moments
