import MST87.TableSound
import MST87.SevenAux

namespace MST87
noncomputable section
namespace Seven
open Septic Septic.Certificate
variable {R : Type} [CommRing R]

theorem divide_unit (w d : R) (h : IsUnit d) : ∃ r : R, r*d=w := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨w*↑v⁻¹, by rw [mul_assoc,Units.inv_mul,mul_one]⟩

theorem star_end (C G u U m d n a : R) (h4 : (4:R)=0)
    (hsq : ∀ x : R, 2*x^2=0 → 2*x=0) (hu : IsUnit u) (hd : IsUnit d)
    (hs : u*U=C^14*m) (hz : 2*U=2*(C^14+G^2))
    (he : 2*(m*d^2+(n^2+d^2)*u)=0) (ha : a*d=n) : 2*a*C^7=2*G := by
  have e : 2*(a*C^7-G)^2=0 := by
    apply (hu.mul (hd.pow 2)).mul_left_cancel
    rw [←ha] at he
    linear_combination C^14*he + 2*d^2*hs - u*d^2*hz - u*d^2*(a*C^7*G+C^14)*h4
  linear_combination hsq _ e

theorem p_end (C D u U m d n P : R) (hu : IsUnit u) (hd : IsUnit d)
    (hs : u * -U = C^14*D^3*m)
    (he : m*d=n*u) (hp : P*d=n) : U = -(C^14*D^3)*P := by
  apply (hu.mul hd).mul_left_cancel
  rw [← hp] at he
  linear_combination -d*hs - C^14*D^3*he

theorem forceF (D a u m g F : R) (ud : IsUnit D) (ua : IsUnit a) (hu : IsUnit u)
    (hs : u * -(0:R) = D^3*a^3*m) (he : m*g=F*u) : F=0 := by
  apply hu.mul_right_cancel
  have hm : m=0 := by
    apply ((ud.pow 3).mul (ua.pow 3)).mul_left_cancel
    simpa using hs.symm
  rw [←he,hm,zero_mul,zero_mul]

theorem quartic_zero (p : Params red) : p.ev quartic = 0 := by
  have h := (p.sections red_four).1
  rw [yz] at h
  exact forceF _ _ _ _ _ _ ud p.ha p.denom.1 h (p.resultF red_four)

theorem stars (p : Params red) (a b : L4)
    (ua : IsUnit (p.ev aD)) (ub : IsUnit (p.ev bD))
    (ha : a * p.ev aD = p.ev aN) (hb : b * p.ev bD = p.ev bN) :
    2*a*(red base)^7=2*red C7 ∧ 2*b*(red base3)^7=2*red D7 := by
  obtain ⟨_,l,m,_⟩ := p.sections red_four
  obtain ⟨_,v,w,_⟩ := p.denom
  exact ⟨star_end _ _ _ _ _ _ _ _ red_four two_square v ua l pair_a (p.resultA red_four) ha,
    star_end _ _ _ _ _ _ _ _ red_four two_square w ub m pair_b
      (p.resultB red_four (quartic_zero p)) hb⟩

theorem proj_product (p : Params red) (P : L4)
    (up : IsUnit (p.ev pD)) (hp : P * p.ev pD = p.ev pN) :
    red (proj 0 (eta^14*eta3^3)) = -((red base)^14*(red base3)^3)*P :=
  p_end _ _ _ _ _ _ _ _ p.denom.2.2.2.2.2 up
    (p.sections red_four).2.2.2.2.2 (p.resultP red_four) hp

end Seven

end
end MST87
