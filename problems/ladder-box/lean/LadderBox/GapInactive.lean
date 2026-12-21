import LadderBox.GapBound
import LadderBox.Inactive

/-!
# Application of inactive-gap elimination to ladder mixed differences
-/

namespace LadderBox.OrderedGaps

open Finset MeasureTheory

variable {n : ℕ} (r : Sector n) (S : Finset (Gap n))

/-- A mixed difference sees only the coordinates in its support. -/
theorem Sector.gapDelta_congr (z : ℂ) (y v : Gap n → ℝ)
    (h : ∀ j ∈ S, y j = v j) :
    gapDelta (r.face y z) S = gapDelta (r.face v z) S :=
  have hm : ∀ J ⊆ S, ∀ D, gapMonomial y J D = gapMonomial v J D :=
    fun J hJ _ => prod_congr rfl fun j _ =>
      if hj : j ∈ J then by simp [hj, h j (hJ hj)] else by simp [hj]
  have he : ∀ J ⊆ S, ∀ i, (r.poly i).eval y J = (r.poly i).eval v J :=
    fun J hJ i => congrArg (1 + ·) (sum_congr rfl fun D _ =>
      congrArg ((r.poly i).coeff D * ·) (hm J hJ D))
  sum_congr rfl fun J hJ => by
    simp only [Sector.face, he J (mem_powerset.mp hJ)]

/-- Integrate the full gap law and extract one factor of q for each
active gap. The complex Laplace parameter z can be varied independently. -/
theorem Sector.integral_delta_gap (z : ℂ) (rate : Gap n → ℝ)
    {q : ℝ} (hq : 0 < q) (hr : ∀ j ∉ S, 0 < rate j) :
    (∫ y, gapDelta (r.face y z) S * ∏ j, ((rate j : ℂ) * q *
      Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ))) ∂unitCube (Gap n)) =
      (q : ℂ) ^ S.card * (∏ j ∈ S, (rate j : ℂ)) *
        ∫ y, gapDelta (r.face y z) S * ∏ j ∈ S,
          Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ)) ∂unitCube (Gap n) := by
  rw [integral_active_gap S _ (r.gapDelta_congr S z) rate hq hr, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    simp only [prod_mul_distrib, prod_const, mul_comm, mul_left_comm, mul_assoc])

end LadderBox.OrderedGaps
