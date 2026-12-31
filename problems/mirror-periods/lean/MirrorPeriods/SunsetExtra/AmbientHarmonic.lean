module

public import MirrorPeriods.SunsetExtra.AmbientAngular
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The harmonic-weighted Bessel series as a radial divided difference
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology


def geoCoeff (k : ℕ) (v : ℝ) : ℂ := (∑ i ∈ range k, v^i : ℝ)

theorem geoCoeff_integral (k : ℕ) :
    (∫ v in Set.Ioo (0:ℝ) 1, geoCoeff k v) = (hNumber k:ℂ) := by
  have ht (i : ℕ) : (∫ v in Set.Ioo (0:ℝ) 1, v^i) = ((i:ℝ)+1)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  have hi (i : ℕ) : IntegrableOn (fun v : ℝ => v^i) (Set.Ioo (0:ℝ) 1) :=
    (continuous_id.pow i).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  simp only [geoCoeff, integral_complex_ofReal,
    integral_finsetSum _ (fun i _ => hi i), ht, hNumber]

theorem geoCoeff_norm (k : ℕ) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    ‖geoCoeff k v‖ ≤ k := by
  rw [geoCoeff, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => pow_nonneg hv.1.le _)]
  exact (sum_le_sum (g := fun _ => (1:ℝ))
    (fun _ _ => pow_le_one₀ hv.1.le hv.2.le)).trans_eq (by simp)

def radialDifference (t : ℂ) (v : ℝ) := (besselI t - besselI (v*t)) / (1-(v:ℂ))

theorem radial_sum (t : ℂ) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    HasSum (fun k => bCoeff false k * t^k * geoCoeff k v) (radialDifference t v) := by
  refine (((bessel_hasSum false t).sub (bessel_hasSum false (v*t))).div_const
    (1-(v:ℂ))).congr_fun (fun k => ?_)
  have hn : 1-(v:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hv.2).ne'
  rw [eq_div_iff hn, mul_assoc, geoCoeff, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, geom_sum_mul_neg, mul_pow]
  ring

theorem besselS_integral (t : ℂ) :
    besselS t = ∫ v in Set.Ioo (0:ℝ) 1, radialDifference t v := by
  have ht : Summable fun k => ‖eulerCoeff (bCoeff false) k * t^k‖ :=
    ((bCoeff_bound false).euler.summable t).norm
  have he : HasSum (fun k => ∫ v in Set.Ioo (0:ℝ) 1,
      bCoeff false k * t^k * geoCoeff k v)
      (∫ v in Set.Ioo (0:ℝ) 1, radialDifference t v) := by
    refine hasSum_integral_of_dominated_convergence
      (fun k _ => ‖eulerCoeff (bCoeff false) k * t^k‖) ?_ ?_ (ae_of_all _ fun _ => ht)
      (integrableOn_const (by simp))
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hv => radial_sum t hv)
    · intro k; exact Continuous.aestronglyMeasurable (by unfold geoCoeff; fun_prop)
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [norm_mul, eulerCoeff, mul_assoc (k:ℂ), norm_mul (k:ℂ), Complex.norm_natCast,
      mul_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_left (geoCoeff_norm k hv) (norm_nonneg _)
  refine (bessel_hasSum true t).unique (he.congr_fun fun k => ?_)
  rw [integral_const_mul, geoCoeff_integral]
  simp only [bCoeff, bWeight, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_one]
  ring

theorem radial_bound (w : ℂ) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    ‖radialDifference (w^2) v‖ ≤ Real.exp (2*|w.re|) * (2*‖w‖) := by
  have hp := sub_pos.mpr hv.2
  rw [radialDifference, norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  exact besselI_diff w ⟨hv.1.le, hv.2.le⟩

theorem besselS_bound (w : ℂ) :
    ‖besselS (w^2)‖ ≤ Real.exp (2*|w.re|) * (2*‖w‖) := by
  rw [besselS_integral]
  have h := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Ioo (0:ℝ) 1))
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hv => radial_bound w hv)
  simpa [measureReal_restrict_apply_univ, Real.volume_real_Ioo] using h

theorem bessel_bound (b : Bool) (w : ℂ) :
    ‖besselSeries b (w^2)‖ ≤ Real.exp (2*|w.re|) * (1 + 2*‖w‖) := by
  cases b
  · exact (besselI_bound w).trans (le_mul_of_one_le_right
      (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity)))
  exact (besselS_bound w).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)

end MirrorPeriods.Sunset