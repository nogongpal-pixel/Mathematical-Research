import MST87.Units
import MST87.Pick
import MST87.FirstPoly

namespace MST87
noncomputable section
open PowerSeries
namespace Cubic

abbrev get2 := pick 3 2
lemma trmul (a b : PS) : get2 (tr a * b) = a * get2 b :=
  pick_mul _ _ (by decide) (by decide) _ _

lemma proj (a b c : PS) :
    get2 (tr a + r * tr b + r^2 * tr c) = ↑(Cc^2) * c := by
  have h0 : get2 (tr a) = 0 := by simpa using pick_only 3 2 0 (by decide) (by decide) (by decide) a
  have h1 : get2 (r * tr b) = 0 := by
    rw [r,mul_assoc,← map_mul]
    simpa using pick_only 3 2 1 (by decide) (by decide) (by decide) ((Cc:PS)*b)
  have h2 : get2 (r^2 * tr c) = ↑(Cc^2) * c := by
    rw [r,mul_pow,mul_assoc,← map_pow,← map_mul,Units.val_pow_eq_pow_val]
    exact pick_only 3 2 2 (by decide) (by decide) (by decide) _
  unfold get2 at *
  rw [pick_add,pick_add,h0,h1,h2,zero_add,zero_add]

lemma d_cancel (x : PS) : ((D/Cc^2 : U) : PS) * (↑(Cc^2)*x) = (D:PS)*x := by
  rw [← mul_assoc,← Units.val_mul,div_mul_cancel]

def y : PS := z * (Q:PS)
def W : PS := 1 - 8*y

lemma cc_W : constantCoeff W = 1 := by simp [W,y,z]

lemma div_unit {x a : PS} (ha : constantCoeff a = 1)
    (h : (512:PS) ∣ a*x) : (512:PS) ∣ x := by
  simpa only [← mul_assoc,invOfUnit_mul a 1 ha,one_mul] using dvd_mul_of_dvd_right h (invOfUnit a 1)

lemma projection1 (e : (Q:PS)=1-2*z) :
    get2 ((1 + 2*r + 4*r^2)^4 * (1+r) * (tr (Q:PS)-2*r^2)) =
      ↑(Cc^2) * a2 z y := by
  have h : tr (Q:PS) = 1 - 2*tr z := by rw [e,map_sub,map_one,map_mul,map_ofNat]
  have hr : r^3 = tr y := r_cube
  rw [h,poly_first (tr z) hr]
  have h0 : a0 (tr z) (tr y) = tr (a0 z y) := by
    simp only [a0,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one]
  have h1 : a1 (tr z) (tr y) = tr (a1 z y) := by
    simp only [a1,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
  have h2 : a2 (tr z) (tr y) = tr (a2 z y) := by
    simp only [a2,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
  rw [h0,h1,h2,proj]

lemma first_pick (e : (Q:PS)=1-2*z)
    (j : JJ * (1 - 2*r)^4 * tr (Q : PS) =
      tr ((D/Cc^2 : U) : PS) * (1+r) * (tr (Q:PS)-2*r^2)) :
    (512:PS) ∣ (Q:PS)*get2 JJ - (D:PS)*P z := by
  have n : (1-2*r)^4*(1+2*r+4*r^2)^4 = tr (W^4) := by
    rw [norm3,W,map_pow,map_sub,map_one,map_mul,map_ofNat,r_cube]
    rfl
  have h : tr (W^4*(Q:PS)) * JJ =
      tr ((D/Cc^2 : U) : PS) * ((1+2*r+4*r^2)^4 * (1+r) * (tr (Q:PS)-2*r^2)) := by
    rw [map_mul,← n]
    linear_combination (1+2*r+4*r^2)^4*j
  have hx := congrArg get2 h
  rw [trmul,trmul,projection1 e,d_cancel] at hx
  apply div_unit (a:=W^4) (by simp [cc_W])
  rw [mul_sub,← mul_assoc,hx, mul_left_comm (W^4),← mul_sub]
  apply dvd_mul_of_dvd_right
  unfold W y
  rw [e]
  exact poly_first_dvd z

end Cubic

end
end MST87
