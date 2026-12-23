import MST87.Projected
import MST87.Ratio
import MST87.FinishAux
import MST87.PolynomialEnd
import MST87.ParamsProof
import MST87.ParamsUnits

namespace MST87
noncomputable section
namespace Seven
open Septic.Certificate

theorem r_value (p : Params red) (r : L4) (ur : IsUnit (p.ev rD))
    (hr : r * p.ev rD = p.ev rN) :
    2*r*(red base3)^3 = 2*(red base)^9 := by
  obtain ⟨_,_,_,w,v,_⟩ := p.denom
  obtain ⟨_,_,_,j,k,_⟩ := p.sections red_four
  exact ratio_end _ _ _ _ _ _ _ _ _ _ _ _ red_four uc p.ha v w u12 ur k j pair_top
    (p.resultR red_four (quartic_zero p)) hr

theorem close_proj {R : Type} [CommRing R] (C D P a b r t U Z : R)
    (he : P+1+2*(a^3*r*(1+r*(1+r))+b*(1+r)*t+a^6*r^5*(1+r)+t)=0)
    (hp : U = -(C^14*D^3)*P)
    (hz : 2*C^14*D^3*(a^3*r*(1+r*(1+r))+b*(1+r)*t+a^6*r^5*(1+r)+t)=Z) :
    U=Z+C^14*D^3 := by
  linear_combination hp - C^14*D^3*he + hz

theorem project_top :
    ∃ a b r t : L4,
      2*a*(red base)^7=2*red C7 ∧ 2*b*(red base3)^7=2*red D7 ∧
      2*r*(red base3)^3=2*(red base)^9 ∧ r*t=1 ∧
      red (proj 0 (eta^14*eta3^3)) =
      2*(red base)^14*(red base3)^3*(a^3*r*(1+r*(1+r))+b*(1+r)*t+a^6*r^5*(1+r)+t)
        +(red base)^14*(red base3)^3 := by
  obtain ⟨p⟩ := params red uc ud
  obtain ⟨up,ur,ua,ub,un⟩ := denom_units red p uc ud red_unit_const
  obtain ⟨P,hP⟩ := divide_unit (p.ev pN) _ up
  obtain ⟨a,ha⟩ := divide_unit (p.ev aN) _ ua
  obtain ⟨b,hb⟩ := divide_unit (p.ev bN) _ ub
  obtain ⟨r,hr⟩ := divide_unit (p.ev rN) _ ur
  have u : IsUnit r := isUnit_of_mul_isUnit_left (hr.symm ▸
    (show IsUnit (p.ev rN) from un) : IsUnit (r * p.ev rD))
  obtain ⟨t,ht⟩ := divide_unit 1 _ u
  rw [mul_comm] at ht
  have hp := polynomial_end _ _ P a b r t red_four (quartic_zero p) up ua ub ur un hP ha hb hr ht
  obtain ⟨h1,h2⟩ := stars p a b ua ub ha hb
  exact ⟨a,b,r,t,h1,h2,r_value p r ur hr,ht,
    close_proj _ _ P a b r t _ _ hp (proj_product p P up hP) rfl⟩

end Seven

end
end MST87
