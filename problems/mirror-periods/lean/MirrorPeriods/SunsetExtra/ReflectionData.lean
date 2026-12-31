module

public import MirrorPeriods.SunsetExtra.InverseLimit
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# The reflected branch and its unit-ball integral
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology Real

def reflectionNormSq {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, (y i)^2

def reflectionBall (n : ℕ) : Set (Fin n → ℝ) := {y | reflectionNormSq y < 1}

def reflectionIntegrand (n : ℕ) (R : ℂ) (y : Fin n → ℝ) : ℂ :=
  (1 + R * (reflectionNormSq y : ℂ)) /
    ((Real.sqrt (1 - reflectionNormSq y) : ℂ) *
      Complex.sqrt (2 + R * (1 + (reflectionNormSq y : ℂ)))) *
    ∏ i, (Complex.sqrt (1 + (n:ℂ) * R * (y i : ℂ)^2 / 2))⁻¹

/-- The integral in the coordinate R = exp(t/2) - 1. -/
def G (n : ℕ) (R : ℂ) : ℂ :=
  ∫ y in reflectionBall n, reflectionIntegrand n R y

def reflectionConstant (n : ℕ) : ℝ :=
  4 * π * (Real.sqrt (2 * (n:ℝ)) / (2 * π)) ^ n

def reflectionSign (n : ℕ) : ℝ := if 4 ∣ n then -1 else 1

def reflectionShift (n : ℕ) (t : ℂ) : ℂ :=
  (reflectionSign n : ℂ) * (reflectionConstant n : ℂ) *
    (Complex.exp (t/2) - 1) ^ (alpha n : ℂ) * G n (Complex.exp (t/2) - 1)

/-- Local singular expansion and the signed second value for even dimension. -/
structure ReflectionLaw (n : ℕ) (f b : ℂ → ℂ) : Prop where
  analytic_f : AnalyticAt ℂ f 1
  analytic_b : AnalyticAt ℂ b 1
  nonzero : b 1 ≠ 0
  branch : ∀ᶠ z in 𝓝[wedge (99/100)] (1:ℂ),
    sourceLog n z = f z + (1-z) ^ (alpha n : ℂ) *
      (if Odd n then Complex.log (1-z) else 1) * b z
  shift : Even n → ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0,
    reflectionShift n t = -2 * (1 - Complex.exp (-(t:ℂ))) ^ (alpha n : ℂ) *
      b (Complex.exp (-(t:ℂ)))

end MirrorPeriods.Sunset
