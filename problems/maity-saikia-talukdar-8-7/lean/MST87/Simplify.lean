import MST87.SevenAux

namespace MST87.Seven
noncomputable section

namespace Simplify
variable {R : Type*} [CommRing R]

lemma power {x y : R} (e : 2*x = 2*y) (n : ℕ) : 2*x^n = 2*y^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    linear_combination x*ih + y^n*e

variable {C D G H a b r s t : R}

lemma s_rule (h4 : (4:R) = 0) (uD : IsUnit D)
    (hp : 2*C^3*D^3 = 2*(C^12+D^12)) (hr : 2*r*D^3 = 2*C^9) :
    2*(1+r)*C^3 = 2*D^9 := by
  apply (uD.pow 3).mul_left_cancel
  linear_combination hp + C^3*hr + C^12*h4

lemma rs_rule (uC : IsUnit C) (uD : IsUnit D)
    (hr : 2*r*D^3 = 2*C^9) (hs : 2*s*C^3 = 2*D^9) :
    2*r*s = 2*C^6*D^6 := by
  apply ((uC.pow 3).mul (uD.pow 3)).mul_left_cancel
  linear_combination s*C^3*hr + C^9*hs

lemma inv_rule (hr : 2*r*D^3 = 2*C^9) (ht : r*t=1) : 2*t*C^9 = 2*D^3 := by
  linear_combination 2*D^3*ht - t*hr

lemma part1 (ha : 2*a*C^7 = 2*G) (hr : 2*r*D^3 = 2*C^9) (hrs : 2*r*s = 2*C^6*D^6) :
    2*C^14*D^3*(a^3*r*(1+r*s)) = 2*((C^2+C^8*D^6)*G^3) := by
  have ha3 := power (x:=a*C^7) (y:=G) (by rw [←mul_assoc,ha]) 3
  have h : 2*C^14*D^3*a^3*r = 2*C^2*G^3 := by
    linear_combination C^14*a^3*hr + C^2*ha3
  linear_combination (1+r*s)*h + C^2*G^3*hrs

lemma part2 (hb : 2*b*D^7 = 2*H) (hs : 2*s*C^3 = 2*D^9) (ht : 2*t*C^9 = 2*D^3) :
    2*C^14*D^3*(b*s*t) = 2*C^2*D^8*H := by
  linear_combination C^5*D^3*b*s*ht + C^2*D^6*b*hs + C^2*D^8*hb

lemma part3 (h4 : (4:R) = 0) (ha : 2*a*C^7 = 2*G) (hr : 2*r*D^3 = 2*C^9)
    (hs : 2*(1+r)*C^3 = 2*D^9) (hrs : 2*r*(1+r) = 2*C^6*D^6) :
    2*C^14*D^3*(a^6*r^5*(1+r)) = 2*((C^5+C^2*D^9)*G^6) := by
  have ha6 := power (x:=a*C^7) (y:=G) (by rw [←mul_assoc,ha]) 6
  have hr3 := power (x:=r*D^3) (y:=C^9) (by rw [←mul_assoc,hr]) 3
  have h : 2*C^14*D^3*(a^6*r^5*(1+r)) = 2*C^5*G^6*r := by
    linear_combination C^14*D^3*a^6*r^4*hrs + C^20*r*a^6*hr3 + C^5*r*ha6
  linear_combination h + C^2*G^6*hs - C^5*G^6*h4

lemma finish (h4 : (4:R) = 0) (uC : IsUnit C) (uD : IsUnit D)
    (hp : 2*C^3*D^3 = 2*(C^12+D^12))
    (ha : 2*a*C^7 = 2*G) (hb : 2*b*D^7 = 2*H)
    (hr : 2*r*D^3 = 2*C^9) (ht : r*t=1) :
    2*C^14*D^3 * (a^3*r*(1+r*(1+r))+b*(1+r)*t+a^6*r^5*(1+r)+t) =
      2*((C^2+C^8*D^6)*G^3+C^2*D^8*H+(C^5+C^2*D^9)*G^6+C^5*D^6) := by
  have hs := s_rule h4 uD hp hr
  have hrs := rs_rule uC uD hr hs
  have ht' := inv_rule hr ht
  linear_combination part1 ha hr hrs + part2 hb hs ht' + part3 h4 ha hr hs hrs + C^5*D^3*ht'

end Simplify
theorem simplify_rhs (a b r t : L4) (ha : 2*a*(red base)^7=2*red C7)
    (hb : 2*b*(red base3)^7=2*red D7) (hr : 2*r*(red base3)^3=2*(red base)^9)
    (ht : r*t=1) :
    let C:=red base; let D:=red base3; let G:=red C7; let H:=red D7
    2*C^14*D^3 * (a^3*r*(1+r*(1+r))+b*(1+r)*t+a^6*r^5*(1+r)+t) =
      2*((C^2+C^8*D^6)*G^3+C^2*D^8*H+(C^5+C^2*D^9)*G^6+C^5*D^6) :=
  Simplify.finish red_four uc ud pair_base ha hb hr ht

end
end MST87.Seven
