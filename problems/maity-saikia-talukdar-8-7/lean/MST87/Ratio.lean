import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Units

namespace MST87.Seven
variable {R : Type} [CommRing R]

theorem ratio_end (C D a m n u v U V d w r : R) (h4 : (4:R)=0)
    (uc : IsUnit C) (ua : IsUnit a) (uu : IsUnit u) (uv : IsUnit v)
    (uV : IsUnit V) (ud : IsUnit d)
    (hs : u*U=C^3*D^3*a^3*m) (hs' : v*V=C^12*a^3*n)
    (hz : 2*U=2*V) (he : 2*(m*v*d+n*u*w)=0) (hr : r*d=w) :
    2*r*D^3=2*C^9 := by
  have un : IsUnit n := isUnit_of_mul_isUnit_right
    (hs' ▸ uv.mul uV : IsUnit (C^12*a^3*n))
  have h : 2 * D^3*m*v = 2 * C^9*n*u := by
    apply ((uc.pow 3).mul (ua.pow 3)).mul_left_cancel
    linear_combination 2*u*hs' - 2*v*hs + u*v*hz
  apply ((un.mul uu).mul ud).mul_left_cancel
  linear_combination D^3*he-d*h+2*n*u*D^3*hr-C^9*n*u*d*h4

end MST87.Seven
