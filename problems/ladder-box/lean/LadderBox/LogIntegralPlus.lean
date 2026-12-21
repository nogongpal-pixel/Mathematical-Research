import LadderBox.ScalarZeta

open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace LadderBox.Scalar

private def minusKernel (y : ℝ) := y⁻¹ * log (1 - y)

theorem integral_log_minus :
    (∫ y in Ioo (0 : ℝ) 1, y⁻¹ * log (1 - y)) = -Sector.zetaNat 2 := by
  rw [← Li₂_one_zeta, Li₂, neg_neg, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  simp only [div_eq_inv_mul]

private theorem square_image :
    (fun y : ℝ => y ^ 2) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  refine Subset.antisymm (Set.image_subset_iff.mpr (fun y hy => ⟨pow_pos hy.1 2, ?_⟩))
    (fun t ht => ⟨√t, ⟨Real.sqrt_pos_of_pos ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩)
  · exact (sq_lt_one_iff_abs_lt_one y).mpr ((abs_of_pos hy.1).trans_lt hy.2)
  · exact (le_abs_self _).trans_lt ((sq_lt_one_iff_abs_lt_one _).mp
      ((Real.sq_sqrt ht.1.le).trans_lt ht.2))

/-- Squaring the coordinate halves this logarithmic integral. -/
theorem integral_log_minus_sq :
    (∫ y in Ioo (0 : ℝ) 1, y⁻¹ * log (1 - y ^ 2)) = -Sector.zetaNat 2 / 2 := by
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t => t ^ 2) (2 * y) (Ioo 0 1) y :=
    fun y _ => by simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt (s := Ioo 0 1)
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    (fun _ hx _ hy => (sq_eq_sq₀ hx.1.le hy.1.le).mp) minusKernel
  rw [square_image] at h
  rw [eq_div_iff (by norm_num), mul_comm, ← integral_const_mul, ← integral_log_minus]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)) h.symm
  rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hy.1), minusKernel]
  field_simp [hy.1.ne']

theorem integral_log_plus :
    (∫ y in Ioo (0 : ℝ) 1, y⁻¹ * log (1 + y)) = Sector.zetaNat 2 / 2 := by
  have hz : 0 < Sector.zetaNat 2 := by rw [Sector.zetaNat_two]; positivity
  have h₁ : IntegrableOn (fun y : ℝ => y⁻¹ * log (1 - y)) (Ioo 0 1) :=
    of_not_not fun h => (neg_ne_zero.mpr hz.ne') (integral_log_minus.symm.trans (integral_undef h))
  have h₂ : IntegrableOn (fun y : ℝ => y⁻¹ * log (1 - y ^ 2)) (Ioo 0 1) :=
    of_not_not fun h => (div_ne_zero (neg_ne_zero.mpr hz.ne') two_ne_zero)
      (integral_log_minus_sq.symm.trans (integral_undef h))
  calc
    _ = ∫ y in Ioo (0 : ℝ) 1, y⁻¹ * log (1 - y ^ 2) - y⁻¹ * log (1 - y) := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
      rw [show 1 - y ^ 2 = (1 + y) * (1 - y) by ring,
        log_mul (add_pos zero_lt_one hy.1).ne' (sub_pos.mpr hy.2).ne',
        mul_add, add_sub_cancel_right]
    _ = _ := by
      rw [integral_sub h₂ h₁, integral_log_minus_sq, integral_log_minus]
      ring

theorem integrable_log_plus :
    IntegrableOn (fun y : ℝ => y⁻¹ * log (1 + y)) (Ioo 0 1) :=
  of_not_not fun h => (show Sector.zetaNat 2 / 2 ≠ 0 by rw [Sector.zetaNat_two]; positivity)
    (integral_log_plus.symm.trans (integral_undef h))

end LadderBox.Scalar
end
