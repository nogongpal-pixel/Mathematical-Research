import LadderBox.ScoreFold
import LadderBox.ObsInt

/-! # The inversion identity for the two gamma scores -/

noncomputable section
namespace LadderBox.Obs

/-- Integrating over the gap first gives a pair of reciprocal
logarithmic primitives. Their average is determined by the two
nonzero centered moments of orders two and three. -/
theorem A_B_inversion {x : ℝ} (hx : 0 < x) :
    A x + B x⁻¹ = Sector.zetaNat 2 * Real.log x - Sector.zetaNat 3 :=
  inversion_of_integrable hx (jointA hx) (jointB (inv_pos.mpr hx))

end LadderBox.Obs
end
