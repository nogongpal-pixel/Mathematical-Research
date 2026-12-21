import LadderBox.GammaMoments
import LadderBox.ScalarZeta

/-! # Exponential averages for the cubic one-gap terms -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set

abbrev unit : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
abbrev rays : Measure (ℝ × ℝ) := Ratio.ray.prod Ratio.ray

def weight (u : ℝ × ℝ) := exp (-u.1) * exp (-u.2)
def centered (x : ℝ) := log x + Real.eulerMascheroniConstant
def ell (x : ℝ) (u : ℝ × ℝ) := log (1 + x * u.1 / u.2)
def obsA (x : ℝ) := ∫ u, weight u * (centered u.1 * ell x u) ∂rays
def obsB (x : ℝ) := ∫ u, weight u * (centered u.2 * ell x u) ∂rays
def obsK (x : ℝ) := ∫ u, weight u * (ell x u ^ 2) ∂rays
def A (x : ℝ) := ∫ s, obsA (x*s) / s ∂unit
def B (x : ℝ) := ∫ s, obsB (x*s) / s ∂unit
def K (x : ℝ) := ∫ s, obsK (x*s) / s ∂unit
def obsJ (a b : ℝ) := ∫ u, ∫ v, weight u * exp (-v) *
    log (1 + b * v / (u.2 + a * u.1)) ∂Ratio.ray ∂rays
def J (a b : ℝ) := ∫ s, ∫ t, obsJ (a*s) (b*s*t) / (s*t) ∂unit ∂unit

end LadderBox.Obs
end
