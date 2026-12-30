module

public import MirrorPeriods.Moments.Margins

/-!
# The complementary pair initializes the strict gap
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {a p : ℝ}

theorem pair_seed (hp : 0 < p) (hs : p ≤ 1/4) :
    Bounds p (p*(2+p)/4) (1-2*p) ((2-2*p-3*p^2)/4) := by
  have hm := mul_le_mul_of_nonneg_left hs hp.le
  refine ⟨hp, hs, ?_, ?_, ?_, ?_⟩
  case refine_4 =>
    unfold bend
    linarith
  all_goals linarith

theorem pair_partial (ha : Inside a) :
    Bounds (a*(1-a)) (second a * second (1-a))
      (a*(1-(1-a)) + (1-a)*(1-a))
      (second a * secondLog (1-a) + secondLog a * second (1-a)) := by
  have hp : a*(1-a) ≤ 1/4 := by linarith only [sq_nonneg (2*a-1)]
  have he := pair_seed (mul_pos ha.pos ha.sub) hp
  unfold second secondLog
  ring_nf at he ⊢
  exact he

end MirrorPeriods.Moments
