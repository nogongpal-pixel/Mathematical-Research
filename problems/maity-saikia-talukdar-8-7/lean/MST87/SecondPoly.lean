import MST87.FirstPoly
namespace MST87
noncomputable section
namespace Cubic
variable {R : Type} [CommRing R]

def b0 (z : R) := 9728*z^4-8512*z^3+1728*z^2+88*z+46
def b1 (z : R) := 1536*z^4-3328*z^3-576*z^2+816*z-284
def b2 (z : R) := 256*z^3+7104*z^2-3456*z+416
def G (z : R) := 32*(-3+2*z-6*z^2+4*z^3-8*z^4)
def homP (u l : R) := 46*l^3-192*u*l^2-160*u^2*l+192*u^3
lemma p_scale (x l : R) : l^3*P x = homP (l*x) l := by
  unfold P homP
  ring

set_option maxHeartbeats 1000000 in
lemma b_poly {a b : R} (e : a^3 = b*(1-2*b)) :
    (1-2*a)*homP (a-a^2-b) (1-4*b) = b0 b + a*b1 b + a^2*b2 b := by
  unfold b0 b1 b2 homP
  linear_combination (384*a^4-1344*a^3 + a^2*(2048-128*b) +
    a*(-768*b^2+704*b-1760) - 4864*b^2 + 2112*b +448)*e

lemma b_cert (b : R) :
    (512:R) ∣ b2 b - (1+2*b)*(1-4*b)^2*G b := by
  refine ⟨16*b^7 - 8*b^6 + 9*b^5 - 2*b^4 + 4*b^3 + 15*b^2 - 8*b + 1,?_⟩
  unfold b2 G
  ring

end Cubic

end
end MST87
