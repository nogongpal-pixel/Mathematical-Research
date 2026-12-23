import MST87.Base
namespace MST87
noncomputable section
namespace Cubic
variable {R : Type} [CommRing R]
def P (z : R) := 46 - 192*z - 160*z^2 + 192*z^3

def a0 (z y : R) :=
  -512*y^3*z - 2048*y^3 - 2304*y^2*z + 288*y^2 - 336*y*z + 150*y - 2*z + 1
def a1 (z y : R) :=
  -1536*y^3 - 2304*y^2*z - 480*y^2 - 864*y*z + 336*y - 18*z + 9
def a2 (z y : R) :=
  -512*y^3 - 1536*y^2*z - 1536*y^2 - 1632*y*z + 480*y - 96*z + 46
set_option maxHeartbeats 1200000 in
lemma poly_first {a y : R} (z : R) (h : a^3=y) :
    (1+2*a+4*a^2)^4*(1+a)*(1-2*z-2*a^2) =
      a0 z y + a*a1 z y + a^2*a2 z y := by
  subst y
  unfold a0 a1 a2
  ring

lemma poly_first_dvd (z : R) :
    (512:R) ∣ a2 z (z*(1-2*z)) - (1-8*(z*(1-2*z)))^4*P z := by
  refine ⟨-24576*z^11 + 69632*z^10 - 59392*z^9 + 2304*z^8 + 30144*z^7 -
    24856*z^6 + 10560*z^5 - 2796*z^4 + 494*z^3 - 60*z^2 + 4*z, ?_⟩
  unfold a2 P
  ring

lemma norm3 (a : R) : ((1-2*a)^4*(1+2*a+4*a^2)^4) = (1-8*a^3)^4 := by
  rw [← mul_pow]
  congr 1
  ring
end Cubic

end
end MST87
