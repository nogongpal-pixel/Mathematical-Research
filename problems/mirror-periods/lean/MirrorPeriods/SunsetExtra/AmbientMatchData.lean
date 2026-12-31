module

public import MirrorPeriods.SunsetExtra.Fiber
public import Mathlib.Analysis.Complex.OpenMapping

/-!
# Matching data on compact inverse images
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Set Filter
open scoped Topology


/-- Compact bounded-height fibers and two analytic functions above the target.
The first projection need not have a nonzero derivative. -/
structure MatchingData (K : Set ℂ) (h B : ℂ → ℂ) (V : Set ℂ) : Prop where
  compact : ∀ r : ℝ, IsCompact {z | z ∈ K ∧ ‖h z‖ ≤ r}
  continuous : ContinuousOn h K
  regular : ∀ z ∈ K, h z ∈ V →
    z ∈ interior K ∧ AnalyticAt ℂ h z ∧ AnalyticAt ℂ B z ∧
      ¬ (h =ᶠ[𝓝 z] fun _ => h z)

/-- Common values of the first projections with equal second projections. -/
def matchSet (K K' : Set ℂ) (h B h' B' : ℂ → ℂ) : Set ℂ :=
  {w | ∃ z ∈ K, ∃ u ∈ K', h z = w ∧ h' u = w ∧ B z = B' u}

end MirrorPeriods.Sunset