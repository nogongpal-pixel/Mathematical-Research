module

public import MirrorPeriods.Index.Height

/-!
# Lower bounds for the order of the cyclic group
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {x c η A B M C m : ℤ} {v p : State}

theorem Bounds.two (h : Bounds x v) (hv : 2 ≤ v.P) : 2 ≤ v.g := by
  have hx := h.input.trans (next_ge x)
  by_contra! hg
  linarith only [h.backward,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ next x-1 by omega),
    mul_le_mul_of_nonneg_left (show v.g ≤ 1 by omega) (show 0 ≤ next x by omega), hx]

theorem Fits.step_size (s : Fits x c η A B M C) (hp : Bounds (next x) p) :
    2 ≤ (step p x).P := by
  exact s.Apos.trans ((le_mul_of_one_le_right (by linarith only [s.Apos])
    (one_le_pow₀ hp.P (n := 2))).trans (s.first.square s.base hp))

theorem Fits.order (s : Fits x c η A B M C) (h : Bounds x v) (hv : 2 ≤ v.P)
    (hm : m = (c*v.P+1)*v.g + η*((x-1)*v.g*v.t-1)) :
    M*v.P^2 ≤ m := by
  have hz : 0 < x-1 := by linarith only [s.base]
  have hx : 0 < x := by omega
  have hu := hx.trans_le (next_ge x)
  have ha : 0 < next x-1 := by linarith only [next_ge x, hz]
  have hp : 0 < v.P := h.P
  have het : 0 < η := s.sub
  have hf : (c*x+η*(x-1)^2)*v.P ≤ x*(c*v.P+η*(x-1)*v.t) := by
    linarith only [mul_le_mul_of_nonneg_left h.forward (mul_pos het hz).le]
  have hb : (next x-1)*v.P ≤ next x*v.g := by linarith only [h.backward]
  have hc : 0 < c := s.coeff
  have ht : 0 < v.t := h.t
  have hh := mul_le_mul hf hb (mul_pos ha hp).le (by positivity)
  have he := mul_le_mul_of_nonneg_left (s.lim.trans (h.two hv)) (mul_pos hx hu).le
  apply Int.le_of_mul_le_mul_left _ (mul_pos hx hu)
  rw [hm]
  linarith only [hh, he, mul_le_mul_of_nonneg_right s.scale (sq_nonneg v.P)]

end MirrorPeriods.Index
