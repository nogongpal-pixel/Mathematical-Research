module

public import MirrorPeriods.Moments.Nonnegative

/-!
# A strict gap between the first two normalized coefficients
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def bend (x : ℝ) := x - x^2/2
def second (c : ℝ) := c*(1+c)/2
def secondLog (c : ℝ) := (1-c)*(2+3*c)/4

structure Bounds (p t d r : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1/4
  low : t ≤ p
  large : 2*p ≤ d
  high : d ≤ 1
  gap : r < bend d

variable {p t d r c : ℝ}

theorem Bounds.dpos (h : Bounds p t d r) : 0 < d :=
  (mul_pos two_pos h.pos).trans_le h.large

theorem Bounds.bend_d (h : Bounds p t d r) : p ≤ bend d := by
  unfold bend
  linarith only [h.large, mul_le_mul_of_nonneg_left h.high h.dpos.le]

theorem Bounds.bend_p (h : Bounds p t d r) : 7*p/8 ≤ bend p := by
  unfold bend
  linarith only [mul_le_mul_of_nonneg_left h.small h.pos.le]

theorem Bounds.inner (h : Bounds p t d r) (hc : Inside c) :
    0 ≤ bend p + c/2*bend d - (2+3*c)/4*t + c/2*(d-p)^2 := by
  have hc' := hc.pos
  linarith only [h.bend_p, mul_le_mul_of_nonneg_left h.bend_d hc'.le,
    mul_le_mul_of_nonneg_left h.low (show 0 ≤ 2+3*c by positivity),
    mul_nonneg hc'.le (sq_nonneg (d-p)), mul_pos hc.sub h.pos, h.pos]

theorem Bounds.step_gap (h : Bounds p t d r) (hc : Inside c) :
    second c * r + secondLog c * t < bend (c*d+(1-c)*p) := by
  have he := mul_nonneg hc.sub.le (h.inner hc)
  have hg := mul_lt_mul_of_pos_left h.gap (div_pos (mul_pos hc.pos (add_pos one_pos hc.pos)) two_pos)
  simp only [bend, second, secondLog] at he hg ⊢
  linarith only [he, hg]

theorem Bounds.step (h : Bounds p t d r) (hc : Inside c) :
    Bounds (c*p) (second c*t) (c*d+(1-c)*p) (second c*r + secondLog c*t) := by
  have hc' := hc.pos
  refine ⟨mul_pos hc' h.pos, (mul_le_of_le_one_left h.pos.le hc.lt.le).trans h.small,
    ?_, ?_, ?_, h.step_gap hc⟩
  · have hs : second c ≤ c := by
      unfold second
      linarith only [mul_pos hc' hc.sub]
    exact (mul_le_mul_of_nonneg_left h.low (show 0 ≤ second c by
      exact div_nonneg (mul_nonneg hc'.le (by positivity)) two_pos.le)).trans
      (mul_le_mul_of_nonneg_right hs h.pos.le)
  · linarith only [mul_le_mul_of_nonneg_left h.large hc'.le, mul_pos hc.sub h.pos]
  linarith only [mul_le_mul_of_nonneg_left h.high hc'.le,
    mul_le_mul_of_nonneg_left h.small hc.sub.le, hc.lt]

end MirrorPeriods.Moments
