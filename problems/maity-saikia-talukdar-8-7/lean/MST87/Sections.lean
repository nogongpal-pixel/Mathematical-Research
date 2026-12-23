import MST87.ReprBase
namespace MST87
noncomputable section
namespace Seven.Params
open Septic
variable {R : Type} [CommRing R] {f : PS →+* R}
variable (p : Params f)
theorem Repr.cube {p : Params f} {z : PS} {c d : R} {v : ℕ → Eqn}
    (hz : p.Repr z c d v) (h : (4:R)=0) :
    p.Repr (z^3) (c^3) (p.ev T.V^2*d^3) (T.conv (T.conv v v) v) := by
  have e := (hz.mul hz h).mul hz h
  rw [show z*z*z=z^3 by ring,show c*c*c=c^3 by ring,
    show p.ev T.V*(p.ev T.V*d*d)*d = p.ev T.V^2*d^3 by ring] at e
  exact e
theorem Repr.fourteen {p : Params f} {z : PS} {c d : R} {v : ℕ → Eqn}
    (hz : p.Repr z c d v) (h : (4:R)=0) :
    let v2 := T.conv v v
    let v7 := T.conv (T.conv v2 v2) (T.conv v2 v)
    p.Repr (z^14) (c^14) (p.ev T.V^13*d^14) (T.conv v7 v7) := by
  have l := hz.mul hz h
  have m := (l.mul l h).mul (hz.cube h) h
  have e := m.mul m h
  convert e using 1 <;> ring
theorem Repr.twelve {p : Params f} {z : PS} {c d : R} {v : ℕ → Eqn}
    (hz : p.Repr z c d v) (h : (4:R)=0) :
    let v3 := T.conv (T.conv v v) v
    let v6 := T.conv v3 v3
    p.Repr (z^12) (c^12) (p.ev T.V^11*d^12) (T.conv v6 v6) := by
  have l := hz.cube h
  have m := l.mul l h
  have e := m.mul m h
  convert e using 1 <;> ring

theorem sections (h : (4:R)=0) :
    let C := f base
    let D := f (tr3 base)
    let e := p.ev
    e T.denB * -f (proj 3 (eta3^3)) = D^3*p.a^3*e (T.bbb 3) ∧
    e T.den14 * f (proj 0 (eta^14)) = C^14 * e (T.a14 0) ∧
    e T.den14B * f (proj 0 (eta3^14)) = D^14 * e (T.b14 0) ∧
    e T.den12 * f (proj 3 (eta^12)) = C^12 * p.a^3 * e (T.a12 3) ∧
    e T.denAB * f (proj 3 (eta^3*eta3^3)) = C^3*D^3 * p.a^3 * e (T.ab3 3) ∧
    e T.denP * -f (proj 0 (eta^14*eta3^3)) = C^14*D^3 * e (T.mix 0) := by
  have l := p.left h
  have m := p.right.cube h
  have t := l.fourteen h
  have w := p.right.fourteen h
  have j := l.twelve h
  have n := (l.cube h).mul m h
  have r := t.mul m h
  have m0 := m 3 (by decide)
  have t0 := t 0 (by decide)
  have w0 := w 0 (by decide)
  have j0 := j 3 (by decide)
  have n0 := n 3 (by decide)
  have r0 := r 0 (by decide)
  rw [show (-eta3)^3 = -(eta3^3) by ring,proj_neg,map_neg] at m0
  rw [show (-eta)^14 = eta^14 by ring,pow_zero,mul_one] at t0
  rw [show (-eta3)^14 = eta3^14 by ring,pow_zero,mul_one] at w0
  rw [show (-eta)^12 = eta^12 by ring] at j0
  rw [show (-eta)^3*(-eta3)^3 = eta^3*eta3^3 by ring] at n0
  rw [show (-eta)^14*(-eta3)^3 = -(eta^14*eta3^3) by ring,proj_neg,map_neg,pow_zero,mul_one] at r0
  exact ⟨m0,t0,w0,j0,n0,r0⟩

theorem denom (p : Params f) :
    IsUnit (p.ev T.denB) ∧ IsUnit (p.ev T.den14) ∧ IsUnit (p.ev T.den14B) ∧
    IsUnit (p.ev T.den12) ∧ IsUnit (p.ev T.denAB) ∧ IsUnit (p.ev T.denP) := by
  obtain ⟨hk,hx,hv,hg,_⟩ := p.scalar_properties
  have k : IsUnit (p.ev T.K) := hk.pow 2
  have v : IsUnit (p.ev T.V) := p.ve.symm ▸ hv
  have g : IsUnit (p.ev T.H) := (hx.mul hg).mul (hk.pow 3)
  have b : IsUnit (p.ev T.denB) := (v.pow 2).mul (g.pow 3)
  have a : IsUnit (p.ev T.denA) := (v.pow 2).mul (k.pow 3)
  have c : IsUnit (p.ev T.den14) := (v.pow 13).mul (k.pow 14)
  exact ⟨b,c,(v.pow 13).mul (g.pow 14),(v.pow 11).mul (k.pow 12),(v.mul a).mul b,(v.mul c).mul b⟩

end Seven.Params

end
end MST87
