module

public import MirrorPeriods.Moments.Half

/-!
# The square-root identity for one half
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries
namespace Half

theorem constant {f : PS} (hc : constantCoeff f = 1) (ht : θ f = 0) : f = 1 := by
  exact Solves.unique (a := 1) (b := 0)
    ⟨by simp, by simp, by simp [θ_one]⟩ ⟨hc, by simp, by simpa using ht⟩

theorem square : (1-X)*F^2 = 1 := by
  apply constant (by simp [F])
  rw [pow_two, θ_mul, θ_mul F F, θ_sub, θ_one, θ_X]
  linear_combination F * period_eq

theorem log_eq : θ H = F-1 := by
  have hg : H*F = G := logMap_mul entry
  have he := companion_eq
  rw [← hg, θ_mul] at he
  have hn : 2*(1-X)*F ≠ 0 := fun h => by
    simpa [F, map_ofNat, two_ne_zero] using congrArg constantCoeff h
  apply mul_left_cancel₀ hn
  linear_combination he - H * period_eq - 2 * square

end Half
end MirrorPeriods.Moments
