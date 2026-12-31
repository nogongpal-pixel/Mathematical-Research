module

public import MirrorPeriods.Sunset.Haar
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Decrease of walk moments with the number of steps

Jensen's inequality is applied pointwise to the leave-one-out means.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology
open Real

variable {n : ℕ}

def meanStep (x : Angles n) := (n:ℝ)⁻¹ • walk x

def omitStep (i : Fin (n+1)) (x : Angles (n+1)) : Angles n := fun j => x (i.succAbove j)

@[fun_prop] theorem continuous_omitStep (i : Fin (n+1)) : Continuous (omitStep i) :=
  continuous_pi fun j => continuous_apply (i.succAbove j)

theorem scaled_mean (m : ℕ) (x : Angles n) :
    scaled x ^ m = ‖meanStep x‖^(2*m) := by
  simp [scaled, height, meanStep, mul_pow, pow_mul, div_eq_inv_mul]

theorem average_omit (hn : n ≠ 0) (x : Angles (n+1)) :
    ∑ i, ((n:ℝ)+1)⁻¹ • meanStep (omitStep i x) = meanStep x := by
  have h : ∀ i, walk (omitStep i x) = walk x - step (x i) :=
    fun i => eq_sub_of_add_eq' (Fin.sum_univ_succAbove (fun j => step (x j)) i).symm
  simp only [meanStep, h, ← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    Nat.cast_succ]
  rw [← walk, add_smul, one_smul, add_sub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]

theorem moment_omit (m : ℕ) (i : Fin (n+1)) :
    ∫ x, scaled (omitStep i x) ^ m ∂torus (n+1) = moment n m := by
  refine ((measurePreserving_piFinSuccAbove (fun _ => angular) i).integral_comp'
    (fun y : Phase × Angles n => scaled y.2 ^ m)).trans ?_
  simpa [moment, torus] using
    (integral_prod_mul (μ := angular) (ν := torus n) (fun _ => (1:ℝ)) (fun x => scaled x ^ m))

theorem scaled_omit (m : ℕ) (hn : n ≠ 0) (x : Angles (n+1)) :
    scaled x ^ m ≤ ∑ i, ((n:ℝ)+1)⁻¹ * scaled (omitStep i x)^m := by
  have h : ConvexOn ℝ Set.univ (fun z : ℂ => ‖z‖^(2*m)) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) (2*m)
  have hw : (∑ _ : Fin (n+1), ((n:ℝ)+1)⁻¹) = 1 := by
    simp [nsmul_eq_mul, Nat.cast_add_one_ne_zero]
  simpa only [average_omit hn, smul_eq_mul, scaled_mean] using
    h.map_sum_le (p := fun i => meanStep (omitStep i x))
      (fun _ _ => inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg n) zero_le_one)) hw
      (fun _ _ => Set.mem_univ _)

theorem moment_step (m : ℕ) (hn : n ≠ 0) : moment (n+1) m ≤ moment n m := by
  have hc : ∀ i, Integrable (fun x : Angles (n+1) =>
      ((n:ℝ)+1)⁻¹ * scaled (omitStep i x)^m) (torus (n+1)) :=
    fun i => int_torus (by fun_prop)
  refine (integral_mono (int_torus (continuous_scaled.pow m))
    (integrable_finsetSum _ (fun i _ => hc i)) (scaled_omit m hn)).trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => hc i)]
  simp [integral_const_mul, moment_omit, nsmul_eq_mul, Nat.cast_add_one_ne_zero]

theorem moment_domb (hn : 4 ≤ n) (m : ℕ) : moment n m ≤ domb m :=
  Nat.le_induction (P := fun k _ => moment k m ≤ domb m)
    (moment_four m).le (fun _ h ih =>
      (moment_step m (Nat.ne_zero_of_lt ((Nat.zero_lt_succ 3).trans_le h))).trans ih) n hn

theorem moment_partial (hn : 4 ≤ n) (N : ℕ) :
    ∑ m ∈ range N, moment n m ≤ 128845/65536 :=
  (sum_le_sum (fun m _ => moment_domb hn m)).trans (domb_partial N)

theorem moment_sum (hn : 4 ≤ n) : Summable (moment n) :=
  summable_of_sum_range_le (moment_nn n) (moment_partial hn)

theorem moment_bound (hn : 4 ≤ n) :
    ∑' m, moment n m ≤ 128845/65536 :=
  Real.tsum_le_of_sum_range_le (moment_nn n) (moment_partial hn)

theorem scaled_lt_ae (hn : 4 ≤ n) : ∀ᵐ x ∂torus n, scaled x < 1 := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (moment_sum hn).tendsto_atTop_zero (Eventually.of_forall fun m => ?_)) measureReal_nonneg
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => pow_nonneg (scaled_nn x) m)
    (int_torus (continuous_scaled (n := n) |>.pow m)) 1
  rw [one_mul] at h
  exact (measureReal_mono (fun _ hx => one_le_pow₀ (le_of_not_gt hx))).trans h

def reciprocal (x : Angles n) := (1 - scaled x)⁻¹

def reciprocalMean (n : ℕ) := ∫ x, reciprocal x ∂torus n

theorem reciprocalMean_sum (hn : 4 ≤ n) : reciprocalMean n = ∑' m, moment n m := by
  have hs : Summable (fun m : ℕ => ∫ x, ‖scaled x ^ m‖ ∂torus n) := by
    simpa only [norm_pow, Real.norm_of_nonneg (scaled_nn _)] using! moment_sum hn
  refine Eq.trans ?_ (integral_tsum_of_summable_integral_norm
    (fun m => int_torus (continuous_scaled.pow m)) hs).symm
  exact integral_congr_ae ((scaled_lt_ae hn).mono fun x hx =>
    (tsum_geometric_of_lt_one (scaled_nn x) hx).symm)

/-- The reciprocal gap estimate in the paper, for the product probability measure
on the actual space of angles. -/
theorem reciprocal_bound (hn : 4 ≤ n) : reciprocalMean n ≤ 128845/65536 :=
  (reciprocalMean_sum hn).trans_le (moment_bound hn)

theorem reciprocal_ge (hn : 4 ≤ n) : 1 ≤ reciprocalMean n := by
  have hm : moment n 0 = 1 := by simp [moment]
  exact hm.symm.trans_le (((moment_sum hn).le_tsum 0 (fun m _ => moment_nn n m)).trans_eq
    (reciprocalMean_sum hn).symm)

theorem reciprocal_integrable (hn : 4 ≤ n) : Integrable reciprocal (torus n) :=
  of_not_not fun h => (zero_lt_one.trans_le (reciprocal_ge hn)).ne' (integral_undef h)

end MirrorPeriods.Sunset
