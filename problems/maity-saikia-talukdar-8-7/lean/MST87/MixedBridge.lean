import MST87.MixedScale
import MST87.Quintuple

namespace MST87.Seven
open PowerSeries

theorem mixed :
    let x := piece 1 * (stretch 3 (by decide) (piece 2))
    let y := piece 4 * (stretch 3 (by decide) (piece 1))
    let w := base * (stretch 3 (by decide) base)
    x*y+x*w+w^2=0 := by
  intro x y w
  let t := stretch 3 (by decide)
  have one := congrArg t quint1
  have three := congrArg t quint3
  simp only [t, map_mul, map_pow, map_neg, stretch_X, ← pow_mul] at one three
  have ex : x*(hh 1*t (hh 3)) = X^168 * (w*(hh 2*t (hh 1))) := by
    apply mul_left_cancel₀ (pow_ne_zero 48 (X_ne_zero (R:=ℤ)))
    have h := congrArg₂ (· * ·) quint1 three
    unfold x w t
    linear_combination h
  have ey : X^168 * (y*(hh 2*t (hh 1))) = -w*(hh 3*t (hh 2)) := by
    have h := congrArg₂ (· * ·) quint2 one
    unfold y w t
    linear_combination h
  have ne : hh 1*t (hh 3) ≠ 0 := by
    intro e
    have h := congrArg constantCoeff e
    rw [map_mul, map_zero, cc_hh _ (by decide) (by decide), one_mul] at h
    have h' : constantCoeff (t (hh 3)) = 1 := by
      simpa [t, ← coeff_zero_eq_constantCoeff, coeff_stretch] using cc_hh 3 (by decide) (by decide)
    exact one_ne_zero (h'.symm.trans h)
  apply mul_right_cancel₀ ne
  have hmix : hh 1 * t (hh 3) - hh 3 * t (hh 2) + X^168 * (hh 2 * t (hh 1)) = 0 :=
    mixed_section
  linear_combination (y+w)*ex + w*ey + w^2*hmix

end MST87.Seven
