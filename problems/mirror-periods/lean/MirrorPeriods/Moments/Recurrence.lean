module

public import MirrorPeriods.Moments.Pair

/-!
# Monotonicity and lower bounds for the quotient recurrence
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {q u v x y r s : ℝ}

theorem next_mono_r (hx : Inside x) (hxq : x ≤ q) (hr : 0 < r) (hrs : r ≤ s) :
    nextRatio q u v x r ≤ nextRatio q u v x s := by
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_left (sub_nonneg.mpr hxq) hr hrs) _) hx.sub.le

theorem Partners.init_upper (h : Partners q u v) :
    (2-u-v)*initial q u v ≤ 1-q := by
  rw [initial, ← mul_div_assoc, div_le_iff₀ h.first.grid.sub]
  linarith only [sq_nonneg (1+q-u-v)]

theorem Partners.next_mono_x (h : Partners q u v)
    (hx : Inside x) (hy : Inside y) (hxy : x ≤ y)
    (hr : 0 < r) (he : r ≤ initial q u v) :
    nextRatio q u v x r ≤ nextRatio q u v y r := by
  have hn : 0 ≤ 2-u-v := by linarith only [h.first.param.lt, h.second.param.lt]
  have hh := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left he hn).trans h.init_upper)
  rw [nextRatio, nextRatio, div_le_div_iff₀ hx.sub hy.sub]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) hh]

theorem Partners.next_lo (h : Partners q u v) (hx : Inside x) :
    u ≤ nextRatio q u v x u := by
  rw [nextRatio, le_div_iff₀ hx.sub, le_sub_comm, div_le_iff₀ h.first.param.pos]
  linarith only [h.prod, mul_nonneg hx.pos.le (sq_nonneg (1-u))]

theorem next_top (q u v r : ℝ) : nextRatio q u v q r = initial q u v := by
  simp [nextRatio, initial]

theorem Partners.init_lo (h : Partners q u v) : u ≤ initial q u v := by
  simpa only [next_top] using h.next_lo h.first.grid

theorem Partners.lower_bound (h : Partners q u v) (hx : Inside x) (hxq : x ≤ q) (hr : u ≤ r) :
    u ≤ nextRatio q u v x r :=
  (h.next_lo hx).trans (next_mono_r hx hxq h.first.param.pos hr)

theorem Partners.controls (h : Partners q u v)
    (hx : Inside x) (hy : Inside y) (hxy : x ≤ y) (hyq : y ≤ q)
    (hr : u ≤ r) (hrs : r ≤ s) (hs : s ≤ initial q u v) :
    nextRatio q u v x r ≤ nextRatio q u v y s := by
  have hr' := h.first.param.pos.trans_le hr
  exact (next_mono_r hx (hxy.trans hyq) hr' hrs).trans
    (h.next_mono_x hx hy hxy (hr'.trans_le hrs) hs)

end MirrorPeriods.Moments
