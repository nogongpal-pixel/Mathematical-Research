import LadderBox.RowValue
import LadderBox.LogCubic
import LadderBox.JBounds
import LadderBox.Triangles
import LadderBox.GammaRatio

/-! # The product-only two-gap rows F1a, F2, F8 and F12 -/
noncomputable section
namespace LadderBox.OrderedGaps
open MeasureTheory Real Set Obs Ratio

private theorem sq_ae : ∀ᵐ p ∂unit.prod unit,
    p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
    (ae_restrict_mem measurableSet_Ioo)).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioo))

def unitProduct (p : ℝ × ℝ) : ℝ :=
  log (1 + p.1 * p.2) / (p.1*p.2)

theorem unitProduct_int : Integrable unitProduct (unit.prod unit) := by
  refine (integrable_const (1 : ℝ)).mono' (show Measurable unitProduct by unfold unitProduct; fun_prop).aestronglyMeasurable ?_
  filter_upwards [sq_ae] with p hp
  have h := mul_pos hp.1.1 hp.2.1
  rw [norm_of_nonneg (show 0 ≤ unitProduct p from div_nonneg
      (log_nonneg (le_add_of_nonneg_right h.le)) h.le), unitProduct, div_le_iff₀ h, one_mul]
  simpa using log_le_sub_one_of_pos (add_pos zero_lt_one h)

private def tri (s t : ℝ) := if s < t then log (1+s) else 0

private theorem tri_slice {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ t, tri s t / (s*t) ∂unit) = -log s * log (1+s) / s := by
  have he : (fun t => tri s t / (s*t)) =
      (Ioi s).indicator (fun t => log (1+s)/s * t⁻¹) := by
    funext t
    by_cases h : s < t <;> simp [tri, h, Set.indicator, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hsub : Ioi s ∩ Ioo 0 1 = Ioo s 1 := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
  have hn : (0:ℝ) ∉ Set.uIcc s 1 := by simp [uIcc_of_le hs.2.le, not_le.mpr hs.1]
  rw [he, integral_indicator measurableSet_Ioi, unit,
    Measure.restrict_restrict measurableSet_Ioi, hsub, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
    integral_inv hn, log_div one_ne_zero hs.1.ne', log_one]
  ring

theorem integral_product_log :
    (∫ p, log (1 + p.1*p.2) / (p.1*p.2) ∂unit.prod unit) =
      3 * LadderBox.Sector.zetaNat 3 / 4 := by
  have hm : Measurable (Function.uncurry tri) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (by fun_prop) measurable_const
  have h1 : (fun p : ℝ × ℝ => tri p.1 (p.1*p.2) / (p.1*p.2))
      =ᵐ[unit.prod unit] (fun _ => 0) := by
    filter_upwards [sq_ae] with p hp
    simp [tri, not_lt.mpr (mul_lt_of_lt_one_right hp.1.1 hp.2.2).le]
  have h2 : (fun p : ℝ × ℝ => tri (p.1*p.2) p.1 / (p.1*p.2))
      =ᵐ[unit.prod unit] unitProduct := by
    filter_upwards [sq_ae] with p hp
    simp [tri, unitProduct, mul_lt_of_lt_one_right hp.1.1 hp.2.2]
  have ha := (integrable_zero _ _ _).congr h1.symm
  have hb := unitProduct_int.congr h2.symm
  have he := (square_triangles hm ha hb).2
  rw [← integral_prod _ ha, ← integral_prod _ hb, integral_congr_ae h1,
    integral_congr_ae h2, integral_zero, zero_add] at he
  refine he.symm.trans ((integral_congr_ae ?_).trans Scalar.integral_mixed_log)
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => tri_slice hs

end LadderBox.OrderedGaps
end
