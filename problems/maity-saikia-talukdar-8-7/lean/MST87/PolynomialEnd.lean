import MST87.Septic.Result

namespace MST87.Seven
open MST87.Septic.Certificate
variable {R : Type} [CommRing R]

private lemma finish_poly (P a b r t pd ad bd rd pn an bn rn : R)
    (up : IsUnit pd) (ua : IsUnit ad) (ub : IsUnit bd) (ur : IsUnit rd) (un : IsUnit rn)
    (hp : P*pd=pn) (ha : a*ad=an) (hb : b*bd=bn) (hr : r*rd=rn) (ht : r*t=1)
    (h : (pn + pd) * ad^6 * bd * rd^6 * rn +
      2 * pd * (an^3 * ad^3 * bd * rd^3 * rn^2 * (rd^2+rn*(rd+rn)) +
      bn * (rd+rn) * ad^6 * rd^6 + an^6 * bd * rn^6 * (rd+rn) + ad^6 * bd * rd^7) = 0) :
    P+1+2*(a^3*r*(1+r*(1+r))+b*(1+r)*t+a^6*r^5*(1+r)+t)=0 := by
  have hu := (((up.mul (ua.pow 6)).mul ub).mul (ur.pow 6)).mul un
  apply hu.mul_right_cancel
  rw [←hp,←ha,←hb,←hr] at h
  rw [←hr]
  linear_combination h + (2*pd*ad^6*bd*rd^7*(b*(1+r)+1))*ht

theorem polynomial_end (k x P a b r t : R) (h4 : (4:R)=0) (hf : quartic.run k x =0)
    (up : IsUnit (pD.run k x)) (ua : IsUnit (aD.run k x)) (ub : IsUnit (bD.run k x))
    (ur : IsUnit (rD.run k x)) (un : IsUnit (rN.run k x))
    (hp : P * pD.run k x = pN.run k x) (ha : a * aD.run k x = aN.run k x)
    (hb : b * bD.run k x = bN.run k x) (hr : r * rD.run k x = rN.run k x)
    (ht : r*t=1) :
    P+1+2*(a^3*r*(1+r*(1+r))+b*(1+r)*t+a^6*r^5*(1+r)+t)=0 := by
  apply finish_poly _ _ _ _ _ _ _ _ _ _ _ _ _ up ua ub ur un hp ha hb hr ht
  have h := reduction k x h4 hf
  let pn := pN.run k x
  let pd := pD.run k x
  let an := aN.run k x
  let ad := aD.run k x
  let bn := bN.run k x
  let bd := bD.run k x
  let rn := rN.run k x
  let rd := rD.run k x
  change (pn + pd) * ad^6 * bd * rd^6 * rn +
      ((2:ℕ):R) * pd * (an^3 * ad^3 * bd * rd^3 * rn^2 * (rd^2+rn*(rd+rn)) +
      bn * (rd+rn) * ad^6 * rd^6 + an^6 * bd * rn^6 * (rd+rn) + ad^6 * bd * rd^7) = 0 at h
  push_cast at h
  exact h

end MST87.Seven
