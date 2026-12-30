module

public import MirrorPeriods.Moments.Slope
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted orthogonal expansion on a finite interval
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {p : ℕ → ℝ} {n : ℕ} {b : ℕ → ℕ → ℝ}

structure Orthogonal (p : ℕ → ℝ) (n : ℕ) (b : ℕ → ℕ → ℝ) : Prop where
  diag : ∀ i ≤ n, 0 < dot p n (b i) (b i)
  off : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → dot p n (b i) (b j) = 0

def sample (n : ℕ) (f : ℕ → ℝ) : Fin (n+1) → ℝ := fun i => f i.val

def synth (n : ℕ) (b : ℕ → ℕ → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => b j.val i.val

def dual (p : ℕ → ℝ) (n : ℕ) (b : ℕ → ℕ → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => p j.val * b i.val j.val / dot p n (b i.val) (b i.val)

open scoped Matrix

theorem project (p : ℕ → ℝ) (n : ℕ) (b : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (i : Fin (n+1)) :
    (dual p n b *ᵥ sample n f) i = dot p n (b i) f / dot p n (b i) (b i) := by
  simp only [Matrix.mulVec, dotProduct, dual, sample, dot, ← Fin.sum_univ_eq_sum_range,
    div_eq_mul_inv, mul_right_comm _ _ (f _), sum_mul]

theorem Orthogonal.inverse (h : Orthogonal p n b) :
    synth n b * dual p n b = 1 := by
  apply mul_eq_one_comm.mpr
  refine Matrix.ext fun i j => ?_
  change (dual p n b *ᵥ sample n (b j)) i = _
  rw [project, Matrix.one_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij, hij, div_self (h.diag _ (Nat.le_of_lt_succ j.isLt)).ne']
  rw [ite_eq_right hij, h.off _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt)
    (fun e => hij (Fin.ext e)), zero_div]

theorem Orthogonal.expand (h : Orthogonal p n b) {i : ℕ} (hi : i ≤ n) :
    height i = ∑ j ∈ range (n+1), b j i * slope p n (b j) := by
  have h' := congrArg (fun A => (A *ᵥ sample n height) ⟨i, Nat.lt_succ_of_le hi⟩) h.inverse
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h'
  change (∑ j : Fin (n+1), b j i * (dual p n b *ᵥ sample n height) j) = height i at h'
  simpa only [project, ← Fin.sum_univ_eq_sum_range, slope] using h'.symm

end MirrorPeriods.Moments
