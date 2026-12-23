import MST87.SevenNorm
import MST87.Scalar

namespace MST87.Seven
variable {R : Type} [CommRing R]

structure Params (red : PS →+* R) where
  a : R
  d : R
  b : R
  c : R
  e : R
  f : R
  k : R
  x : R
  ha : IsUnit a
  hd : IsUnit d
  hc : IsUnit c
  hk : k*d=a^2
  hx : x*c=a^3
  hprod : a*d*b=1
  hprod' : c*e*f=1
  hclass : a+b^2+d^2*b=0
  hmix : (a*e)*(b*c)+(a*e)+1=0
  pa : red (piece 1) = red base * a
  pd : red (piece 2) = red base * d
  pb : red (piece 4) = red base * b
  pc : red (stretch 3 (by decide) (piece 1)) = red (stretch 3 (by decide) base)*c
  pe : red (stretch 3 (by decide) (piece 2)) = red (stretch 3 (by decide) base)*e
  pf : red (stretch 3 (by decide) (piece 4)) = red (stretch 3 (by decide) base)*f

end MST87.Seven
