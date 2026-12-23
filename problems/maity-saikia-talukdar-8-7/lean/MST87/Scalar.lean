import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Units
namespace MST87.Seven
variable {R : Type} [CommRing R]

theorem scalar (a d b c e f k x : R) (ha : IsUnit a) (_hd : IsUnit d) (_hc : IsUnit c)
    (hk : k*d=a^2) (hx : x*c=a^3) (hprod : a*d*b=1) (hprod' : c*e*f=1)
    (hclass : a+b^2+d^2*b=0) (hmix : (a*e)*(b*c)+(a*e)+1=0) :
    IsUnit k ∧ IsUnit x ∧ IsUnit (1+k) ∧ IsUnit (k+x) ∧
    (1+k)*a^7= -k^3 ∧ k^2*b= -(1+k)*a^4 ∧
    (k+x)*a*e= -x ∧ a^2*f= -(k+x) := by
  have ku : IsUnit k := isUnit_of_mul_isUnit_left (hk.symm ▸ ha.pow 2 : IsUnit (k*d))
  have xu : IsUnit x := isUnit_of_mul_isUnit_left (hx.symm ▸ ha.pow 3 : IsUnit (x*c))
  have flipped : b+d^2+a^2*d=0 := by
    linear_combination a*d*hclass - (b+d^2)*hprod
  have y : k^2*b= -(1+k)*a^4 := by
    linear_combination k^2*flipped - (k*d+a^2+a^2*k)*hk
  have z : (1+k)*a^7= -k^3 := by
    linear_combination - k^3*hprod + k*a*d*y - (1+k)*a^5*hk
  have hku : IsUnit (1+k) :=
    isUnit_of_mul_isUnit_left (z.symm ▸ (ku.pow 3).neg : IsUnit ((1+k)*a^7))
  have t : k=a^3*b := by linear_combination a*b*hk - k*hprod
  have u : (k+x)*a*e= -x := by linear_combination x*hmix + a*e*t - a*b*e*hx
  have v : a^2*f= -(k+x) := by
    apply ha.mul_right_cancel
    linear_combination c*f*u - (k+x)*a*hprod' - f*hx
  exact ⟨ku,xu,hku,isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left
    (u.symm ▸ xu.neg : IsUnit ((k+x)*a*e))),z,y,u,v⟩

end MST87.Seven

