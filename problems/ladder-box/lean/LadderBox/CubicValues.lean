import LadderBox.OffDiagonal
import LadderBox.FoldAverage
import LadderBox.ReflectRows
import LadderBox.RowHypotheses

/-! # Realizing the scalar table as integrals

The arguments of the three crossed integrals all use the same variable r/x.
In the first row this parameter occurs reciprocally within the integrand. -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set Double
variable {x : ℝ}

def values (x : ℝ) : Rates.Values where
  A := A x
  A' := A x⁻¹
  B := B x
  B' := B x⁻¹
  K := K x
  K' := K x⁻¹
  Jxx := J x x
  Jz1 := J x⁻¹ 1
  J1z := J 1 x⁻¹
  v₃ := ∫ r in Ioi (0 : ℝ), p r * squareMean (rowThree (r/x))
  v₅ := ∫ r in Ioi (0 : ℝ), p r * squareMean (rowFive (r/x))
  v₉ := valNine
  v₁₀ := ∫ r in Ioi (0 : ℝ), p r * squareMean (rowTen (r/x))
  v₁₁ := valEleven

theorem scalar_relations (hx : 0 < x) : Rates.ScalarRelations x (values x) := by
  refine ⟨A_B_inversion hx, ?_, K_eq hx, ?_, off_diagonal_sum hx, valNine_add_valEleven, ?_⟩
  · simpa only [values, inv_inv, Real.log_inv, mul_neg, neg_mul] using
      A_B_inversion (inv_pos.mpr hx)
  · simpa only [values, Real.log_inv] using K_eq (inv_pos.mpr hx)
  · exact (average_rows hx).trans (Double.across_zeta hx).symm

theorem unit_score :
    A 1 + B 1 + K 1 = Sector.zetaNat 3 := by
  rw [A_one, B_one, K_one]
  ring

end LadderBox.Obs
end
