import LadderBox.ActiveRadius
import LadderBox.Holomorphic
import LadderBox.Gamma
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bulk contribution to the sector integral

The empty face is the product of the Gamma factors in (3).
Its complex continuation is analytic at the origin by a uniform
integrable majorant on the positive orthant.
-/

noncomputable section
namespace LadderBox

open MeasureTheory Real Finset Filter Metric
open scoped Topology

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Shift at t₀ and at each of the n ordinary Gamma variables. -/
def sectorShift (n k : ℕ) : Option (Fin n) → ℝ
  | none => -2 * (k : ℝ)
  | some i => if i.val < k then 1 else -1

theorem sectorShift_shapes {n k : ℕ} (hk : k ≤ n) {q : ℝ} (hq : 0 ≤ q)
    (hs : 2 * (n : ℝ) * q < 1) : ∀ i, 0 < 1 + sectorShift n k i * q
  | none => by
    have hkn : (k : ℝ) * q ≤ n * q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hq
    linarith [
      show 1 + sectorShift n k none * q = 1 + -2 * k * q from rfl]
  | some i =>
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Fin.pos i))
    have hq' : q < 1 := by linarith [mul_le_mul_of_nonneg_right hn hq]
    (show 0 < 1 + (if i.val < k then (1 : ℝ) else -1) * q from
      (if h : i.val < k then by simpa only [if_pos h, one_mul] using
        (add_pos_of_pos_of_nonneg zero_lt_one hq)
       else by simpa only [if_neg h, neg_one_mul, ← sub_eq_add_neg] using
        (sub_pos.mpr hq')))

theorem shiftedGamma_measurable (β : κ → ℝ) (q : ℂ) : Measurable (shiftedGamma β q) := by
  unfold shiftedGamma
  fun_prop

theorem shiftedGamma_differentiable (β : κ → ℝ) (t : κ → ℝ) :
    Differentiable ℂ fun q => shiftedGamma β q t := by
  unfold shiftedGamma
  fun_prop

theorem activeWeight_empty_integral (ι : Type*) [Fintype ι]
    (β : κ → ℝ) (rate : ι → ℝ) (q : ℂ) :
    (∫ w, activeWeight ∅ β rate q w ∂ladderMeasure κ ι) =
      ∫ t, shiftedGamma β q t ∂positiveOrthant κ :=
  have hm : (unitCube ι).real Set.univ = 1 := by
    simp [Measure.real, unitCube, Measure.pi_univ, Real.volume_Ioo]
  by simpa only [activeWeight, prod_empty, mul_one, hm, one_smul] using
    (integral_fun_fst (μ := positiveOrthant κ) (ν := unitCube ι) (shiftedGamma β q))


/-- Holomorphy at zero of the full product integral, independent of the
dimension and of the sizes or signs of the fixed shift coefficients. -/
theorem analytic_shiftedGamma (β : κ → ℝ) :
    AnalyticAt ℂ (fun q => ∫ t, shiftedGamma β q t ∂positiveOrthant κ) 0 :=
  let b := ∑ i, |β i|
  have hβ : ∀ i, |β i| ≤ b := fun i =>
    single_le_sum (f := fun j => |β j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have h₀ : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hb : ∀ᶠ u : ℝ in 𝓝[>] 0, b * u < 1 / 2 :=
    ((show ContinuousAt (fun u => b * u) (0 : ℝ) from
      continuousAt_const.mul continuousAt_id).tendsto.eventually_lt_const
      (show b * 0 < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds
  (h₀.and hb).exists.elim fun R hR =>
    analytic_integral_disk (F := shiftedGamma β) hR.1
      (fun q => (shiftedGamma_measurable β q).aestronglyMeasurable)
      (Eventually.of_forall (shiftedGamma_differentiable β))
      (gammaEnvelope_integrable (d := 3/4) (by norm_num) (by norm_num) 1 0
        (1/4) (fun _ : κ => 0))
      ((ae_positiveOrthant κ).mono fun t ht q hq =>
        have hC : 1 + (0 : ℝ) ≤ 1 * exp (2 * gammaLogSize t) := by
          simpa only [add_zero, one_mul] using one_le_exp
            (mul_nonneg zero_le_two (gammaLogSize_nonneg t))
        have hd : b * R + 2 * 0 + 1 / 4 ≤ 3 / 4 := by linarith [hR.2]
        by simpa only [rpow_zero, mul_one] using
          (shiftedGamma_dominated ht hβ (mem_ball_zero_iff.mp hq).le le_rfl hC
            (le_refl 0) le_rfl (by norm_num : (0 : ℝ) < 1 / 4) hd))

/-- The unnormalized zero-support contribution with the sector prefactor. -/
def sectorBulk (n k : ℕ) (L : ℝ) (q : ℂ) : ℂ :=
  Complex.exp (q * (2 * (k : ℂ) - (n : ℂ)) * (L : ℂ) -
    (n : ℂ) * (Real.eulerMascheroniConstant : ℂ) * q) *
    ∫ t, shiftedGamma (sectorShift n k) q t ∂positiveOrthant (Option (Fin n))

theorem analytic_sectorBulk (n k : ℕ) (L : ℝ) :
    AnalyticAt ℂ (sectorBulk n k L) 0 :=
  have he : Differentiable ℂ (fun q : ℂ =>
      Complex.exp (q * (2 * (k : ℂ) - (n : ℂ)) * (L : ℂ) -
        (n : ℂ) * (Real.eulerMascheroniConstant : ℂ) * q)) := by fun_prop
  (he.analyticAt 0).mul (analytic_shiftedGamma (sectorShift n k))

theorem sectorBulk_eq_G {n k : ℕ} (hk : k ≤ n) (L : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hs : 2 * (n : ℝ) * q < 1) :
    sectorBulk n k L (q : ℂ) = (Sector.G n k L q : ℂ) := by
  rw [sectorBulk, shiftedGamma_real_integral _ q (sectorShift_shapes hk hq hs),
    ← Sector.prod_gamma_eq_G hk (sectorShift n k) rfl (fun _ => rfl) L q]
  simp


/-- The interval in the manuscript, in the reciprocal notation of (3). -/
theorem sectorBulk_eq_G_strip {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (L : ℝ) {q : ℝ} (hq : 0 < q) (hs : q < 1 / (2 * (n : ℝ))) :
    sectorBulk n k L (q : ℂ) = (Sector.G n k L q : ℂ) :=
  sectorBulk_eq_G hk L hq.le
    ((mul_comm _ q).trans_lt ((lt_div_iff₀ (mul_pos zero_lt_two (Nat.cast_pos.mpr hn))).mp hs))

end LadderBox
end

