module

public import MirrorPeriods.Index.Order

/-!
# An eighth-power bound for the defect of the index formula
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {x c η A B M C m d w : ℤ} {v p q : State}

theorem Fits.power (s : Fits x c η A B M C) {r t b : ℤ}
    (hr : 0 < r) (ht : 0 < t) (hb : 0 < b) (hd : 0 ≤ d)
    (h : d ≤ cap x c * t * b) (h₁ : A*t^2 ≤ r) (h₂ : B*b^2 ≤ t)
    (hm : M*r^2 ≤ m) : d^8 ≤ C^8 * m^3 := by
  have hA : 0 < A := by linarith only [s.Apos]
  have hB : 0 < B := s.Bpos
  have hM : 0 < M := s.Mpos
  have hc := mul_le_mul_of_nonneg_right s.comparison (show 0 ≤ t^8*b^8 by positivity)
  have hc₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 4)
    (show 0 ≤ C^8*M^3*A^6*t^8 by positivity)
  have hc₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 6)
    (show 0 ≤ C^8*M^3 by positivity)
  have hc₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 3)
    (show 0 ≤ C^8 by positivity)
  linarith only [pow_le_pow_left₀ hd h 8, hc, hc₂, hc₁, hc₀]

theorem Fits.bound (s : Fits x c η A B M C)
    (hv : v = step p x) (hp : p = step q (next x))
    (hq : Bounds (next (next x)) q) (hw : (next x-1)*p.g*p.t-1 = p.P*w)
    (hd : d ∣ c*v.P + 1) (ht : d ∣ (x-1)*v.g*v.t-1) (hd₀ : 0 ≤ d)
    (hm : m = (c*v.P+1)*v.g + η*((x-1)*v.g*v.t-1)) :
    0 < m ∧ d^8 ≤ C^8 * m^3 := by
  have hu := s.base.trans (next_ge x)
  have bp : Bounds (next x) p := hp.symm ▸ hq.advance hu
  have bv : Bounds x v := hv.symm ▸ bp.advance s.base
  have ho := s.order bv (hv.symm ▸ s.step_size bp) hm
  obtain ⟨hl, hh⟩ := s.height bp hq hw
  have hj := (Int.le_of_dvd hl (short_dvd hv hp hw hd ht)).trans hh
  refine ⟨(mul_pos (show 0 < M from s.Mpos) (pow_pos (show 0 < v.P from bv.P) 2)).trans_le ho,
    s.power bv.P bp.P hq.P hd₀ hj ?_ ?_ ho⟩
  · exact hv.symm ▸ s.first.square s.base bp
  exact hp.symm ▸ s.second.square hu hq

end MirrorPeriods.Index
