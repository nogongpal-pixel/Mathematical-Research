import LadderBox.ActiveDomination

/-!
# Integrability of the gap factors on the positive real slice
-/

namespace LadderBox

open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gapProduct_integrable (S : Finset ι) (rate : ι → ℝ)
    {q : ℝ} (hq : 0 < q) (hr : ∀ j, 0 < rate j) :
    Integrable (fun y : ι → ℝ => ∏ j ∈ S,
      Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ))) (unitCube ι) :=
  let a := fun j => if j ∈ S then rate j * q - 1 else 0
  have ha : ∀ j, -1 < a j := fun j =>
    if hj : j ∈ S then by simpa [a, hj] using mul_pos (hr j) hq
    else by simp [a, hj]
  have h : Integrable (fun y : ι → ℝ => ∏ j, (y j) ^ (a j)) (unitCube ι) :=
    Integrable.fintype_prod (f := fun j (x : ℝ) => x ^ (a j))
      (μ := fun _ => volume.restrict (Set.Ioo (0 : ℝ) 1))
      (fun j => (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (ha j))
  (h.ofReal (𝕜 := ℂ)).congr ((ae_unitCube ι).mono fun y hy =>
    calc
      _ = ∏ j, if j ∈ S then Complex.exp (((rate j : ℂ) * q - 1) *
          (Real.log (y j) : ℂ)) else 1 :=
        (Complex.ofReal_prod _ _).trans (prod_congr rfl fun j _ =>
          if hj : j ∈ S then by
            simp [a, hj, Real.rpow_def_of_pos (hy j).1, mul_comm (Real.log (y j) : ℂ)]
          else by simp [a, hj])
      _ = _ := by simp only [prod_ite_mem, univ_inter])

end LadderBox
