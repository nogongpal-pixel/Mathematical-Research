module

public import MirrorPeriods.Moments.SeriesLimits
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summation of a series and its Euler derivative at one
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def Total (f : PS) (y : ℝ) := HasSum (fun n => coeff n f) y

structure Jet (f : PS) (y z : ℝ) : Prop where
  val : Total f y
  slope : Total (θ f) z

variable {f g : PS} {x y z w : ℝ}

theorem Total.mul (hf : Total f x) (hg : Total g y) : Total (f*g) (x*y) := by
  unfold Total at hf hg ⊢
  have h : ∀ (a : PS) (b : ℝ), Total a b → Summable (fun n => ‖coeff n a‖) :=
    fun _ _ hs => by simpa only [Real.norm_eq_abs] using (HasSum.summable hs).abs
  rw [← hf.tsum_eq, ← hg.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (h f x hf) (h g y hg)]
  simpa only [coeff_mul] using (summable_sum_mul_antidiagonal_of_summable_norm'
    (h f x hf) hf.summable (h g y hg) hg.summable).hasSum

theorem Total.add (hf : Total f x) (hg : Total g y) : Total (f+g) (x+y) := by
  simpa only [Total, map_add] using HasSum.add hf hg

theorem Total.sub (hf : Total f x) (hg : Total g y) : Total (f-g) (x-y) := by
  simpa only [Total, map_sub] using HasSum.sub hf hg

theorem Jet.unique (hf : Jet f x y) (hg : Jet f z w) : x = z ∧ y = w := by
  exact ⟨HasSum.unique hf.val hg.val, HasSum.unique hf.slope hg.slope⟩

theorem Jet.mul (hf : Jet f x y) (hg : Jet g z w) : Jet (f*g) (x*z) (y*z+x*w) := by
  refine ⟨hf.val.mul hg.val, ?_⟩
  simpa only [θ_mul] using (hf.slope.mul hg.val).add (hf.val.mul hg.slope)

theorem total_C (x : ℝ) : Total (C x) x := by
  simpa only [Total, coeff_C] using hasSum_ite_eq (0 : ℕ) x

theorem total_X : Total X 1 := by
  simpa only [Total, coeff_X] using hasSum_ite_eq (1 : ℕ) (1 : ℝ)

theorem total_one : Total 1 1 := by simpa using total_C 1

theorem jet_line (x : ℝ) : Jet (line x) (1-x) (-x) := by
  have ht := (total_C x).mul total_X
  rw [mul_one] at ht
  refine ⟨total_one.sub ht, ?_⟩
  simpa [line, θ_sub, θ_one, θ_mul, θ_C, θ_X] using (total_C 0).sub ht

end MirrorPeriods.Moments
