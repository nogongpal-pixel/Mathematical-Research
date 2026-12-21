import LadderBox.Fourth

/-! # Harmonic polylogarithms in the cubic coefficient -/
noncomputable section
namespace LadderBox.Double
open Real MeasureTheory Set

/-- The real harmonic polylogarithm with word (-1,0,0). -/
def Hm00 (x : ℝ) := ∫ t in Ioo (0 : ℝ) x, (log t)^2/2/(1+t)

private theorem harmonic_kernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => (1+t)⁻¹) (Ioo (0 : ℝ) x) ∧
    (∫ t in Ioo (0 : ℝ) x, (1+t)⁻¹) = log (1+x) := by
  have hc : ContinuousOn (fun t => (1+t)⁻¹) (Icc (0 : ℝ) x) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun _ ht =>
      (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne'
  refine ⟨hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹) 1, add_zero,
    integral_inv_of_pos zero_lt_one (add_pos zero_lt_one hx), div_one]

theorem Hm00_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => (log t)^2/2/(1+t)) (Ioo (0 : ℝ) x) := by
  refine ((h_int hx).integrable.sub ((harmonic_kernel hx).1.integrable.const_mul
    (3*Sector.zetaNat 2))).congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply, h, zetaTwo_eq, div_eq_mul_inv, add_mul, add_sub_cancel_left]

/-- Separate the two harmonic polylogarithms of words (-1,0,0) and (-1). -/
theorem H_harmonic {x : ℝ} (hx : 0 < x) :
    H x = Hm00 x + 3*Sector.zetaNat 2 * log (1+x) := by
  obtain ⟨hi, he⟩ := harmonic_kernel hx
  rw [H_formula x, Hm00]
  simp_rw [add_div, div_eq_mul_inv (3*Sector.zetaNat 2)]
  rw [integral_add (Hm00_integrable hx) (hi.integrable.const_mul _), integral_const_mul, he]

end LadderBox.Double
end
