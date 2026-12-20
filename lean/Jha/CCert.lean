import Jha.CStep

/-! The polynomial WZ certificate and its first-order part in characteristic p. -/
namespace Jha.C
open TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 3000000 in
lemma polynomial (t w : A p) :
    (w+3*t+1)*w^5 * P (t+1) w - (w+t+1)^5 * (w-2*t-1) * P (t+1) (w-1) =
    -(2*w+t+1) * (-(t+1)^5 * ((w-2*t-1)*(w-2*t-2)*(w+3*t+1)*(w+3*t+2)*(w+3*t+3))) +
      (4*t+2)^5 * (2*w+t) * (w+t+1)^5 := by
  unfold P Q
  ring

lemma combine {u v z x b y a d k c q r : A p}
    (hb : fst b ≠ 0) (hd : fst d ≠ 0)
    (hu : v*x*b = u*y*a) (hz : z*(d*b) = u*r)
    (hp : y*a*c - b*(x-1)*q = -(k+1)*r + d*k*b) :
    -x*c*d⁻¹*v - -(x-1)*q*d⁻¹*u = (k+1)*z - k*u := by
  have h : IsUnit (d*b) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, fst_mul]
    exact mul_ne_zero hd hb
  apply h.mul_right_cancel
  have hi := TrivSqZeroExt.inv_mul_cancel (x := d) hd
  linear_combination -c*hu - u*hp - (k+1)*hz + (-x*c*v+(x-1)*q*u)*b*hi

end Jha.C
