module

public import MirrorPeriods.Index.Constants

/-!
# Strict positivity and the height bound for the smaller multiple
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {x c η A B M C w : ℤ} {p q : State}

theorem Fits.lower (s : Fits x c η A B M C) (hp : Bounds (next x) p)
    (hw : w ≤ (next x-1)*p.P) :
    w ≤ (x-1)^2*((next x-1)*x*extra p.t x+(x-1)) := by
  have hz : 1 ≤ x-1 := by linarith only [s.base]
  have ha : 0 < next x-1 := by linarith only [hp.input]
  have hh : p.P ≤ x*extra p.t x :=
    (le_mul_of_one_le_left (show 0 < p.P from hp.P).le
      (show 1 ≤ A by linarith only [s.Apos])).trans (s.first.lower s.base hp)
  have he : (next x-1)*p.P ≤ (next x-1)*x*extra p.t x+(x-1) := by
    linarith only [hz, mul_le_mul_of_nonneg_left hh ha.le]
  exact (hw.trans he).trans (le_mul_of_one_le_left
    ((mul_pos ha (show 0 < p.P from hp.P)).le.trans he) (one_le_pow₀ hz))

theorem Fits.upper (s : Fits x c η A B M C) (hp : Bounds (next x) p)
    (hw : 0 ≤ w) :
    (x-1)^2*((next x-1)*x*extra p.t x+(x-1)) - w ≤
      ((x-1)^3+(x-1)^2*(next x-1)*x*(1+(x-1)^2))*p.P := by
  have hx : 0 < x := by linarith only [s.base]
  have hz : 0 < x-1 := by linarith only [s.base]
  have ha : 0 < next x-1 := by linarith only [hp.input]
  have h : extra p.t x ≤ (1+(x-1)^2)*p.P := by
    simpa only [extra, add_mul, one_mul] using add_le_add hp.P
      (mul_le_mul_of_nonneg_left hp.upper (sq_nonneg (x-1)))
  linarith only [hw, mul_le_mul_of_nonneg_left h
    (show 0 ≤ (x-1)^2*(next x-1)*x by positivity),
    mul_le_mul_of_nonneg_left hp.P (pow_nonneg hz.le 3)]

theorem Fits.height (s : Fits x c η A B M C) (hp : Bounds (next x) p)
    (hq : Bounds (next (next x)) q) (hw : (next x-1)*p.g*p.t-1 = p.P*w) :
    0 < small c x w p q ∧ small c x w p q ≤ cap x c * p.P * q.P := by
  obtain ⟨hl, hu⟩ := hp.w hw
  have hz : 0 < x-1 := by linarith only [s.base]
  have hcq := mul_pos (show 0 < c from s.coeff) (show 0 < q.P from hq.P)
  unfold small
  refine ⟨add_pos_of_pos_of_nonneg (mul_pos (pow_pos hz _) (show 0 < q.g from hq.g))
    (mul_nonneg hcq.le (sub_nonneg.mpr (s.lower hp hu))), ?_⟩
  have hg : q.g ≤ p.P*q.P := hq.upper'.trans
    (le_mul_of_one_le_left (show 0 < q.P from hq.P).le hp.P)
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (x-1)),
    mul_le_mul_of_nonneg_left (s.upper hp hl) hcq.le]

end MirrorPeriods.Index
