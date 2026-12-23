import MST87.Base
namespace MST87
noncomputable section

theorem ringA (a b c d q x y l m r s : PS)
    (hp : (b*c+q^2*a*d)^2 = l*m*(r*s))
    (ha : a*b=r^2) (hc : c*d=s^2)
    (half : l*m-x*y=4*q^2*r*s) :
    (b*c-q^2*a*d)^2 = x*y*(r*s) := by
  linear_combination hp - 4*q^2*(c*d)*ha - 4*q^2*r^2*hc + r*s*half

theorem ringB (a b c d q x y u : PS)
    (hh : u * (b*c - q^2*a*d) = x*y*(b*c + q^2*a*d)) :
    (u-x*y)*(b*c+q^2*a*d) = 2*q^2*a*d*u := by
  linear_combination hh

theorem ringC (a b c d q x y u : PS)
    (hu : a*c-4*q^4*b*d=u)
    (hx : a^2-4*q^2*b^2=x^2)
    (hy : c^2-4*q^6*d^2=y^2)
    (hh : u * (b*c - q^2*a*d) = x*y*(b*c + q^2*a*d)) :
    ((a^2+4*q^2*b^2)*u + 8*q^2*a*b*(b*c-q^2*a*d) + x^3*y) * (b*c+q^2*a*d) =
      2*a*b*(a^2+4*q^2*b^2)*y^2 := by
  linear_combination -x^2*hh - u*(b*c-q^2*a*d)*hx -
    2*a*b*(a*c+4*q^4*b*d)*hu + 2*a*b*(a^2+4*q^2*b^2)*hy

end
end MST87
