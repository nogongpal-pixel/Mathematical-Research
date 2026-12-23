import MST87.Leading
import MST87.Quintuple

namespace MST87.Seven
open PowerSeries MST87.Septic.Certificate
variable {R : Type} [CommRing R]

private lemma ratio (red : PS →+* R) (a b : PS) (hb : constantCoeff b = 1) :
    ∃ z : PS, constantCoeff z = constantCoeff a ∧ red z * red b = red a := by
  have h : a * invOfUnit b 1 * b = a := by
    rw [mul_assoc,invOfUnit_mul _ _ hb,mul_one]
  refine ⟨_,?_, by rw [←map_mul,h]⟩
  simpa only [map_mul (constantCoeff (R:=ℤ)) (_ * _) b,hb,mul_one] using congrArg constantCoeff h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem denom_units (red : PS →+* R) (p : Params red)
    (hC : IsUnit (red base)) (hD : IsUnit (red (stretch 3 (by decide) base)))
    (hU : ∀ a : PS, ¬ (2:ℤ) ∣ constantCoeff a → IsUnit (red a)) :
    IsUnit (pD.run p.k p.x) ∧ IsUnit (rD.run p.k p.x) ∧ IsUnit (aD.run p.k p.x) ∧
    IsUnit (bD.run p.k p.x) ∧ IsUnit (rN.run p.k p.x) := by
  let t := stretch 3 (by decide)
  have A : red X ^ 48 * (p.a * red (hh 1)) = - red (hh 2) := by
    have h := congrArg red quint1
    rw [map_mul, map_pow, map_mul, p.pa, map_neg, map_mul] at h
    apply hC.mul_left_cancel
    linear_combination h
  have D : p.d * red (hh 3) = -(red X ^ 72 * red (hh 1)) := by
    have h := congrArg red quint3
    rw [map_mul,p.pd,map_neg,map_mul,map_pow,map_mul] at h
    apply hC.mul_left_cancel
    linear_combination h
  have C : red X ^ 144 * (p.c * red (t (hh 1))) = - red (t (hh 2)) := by
    have h := congrArg red (congrArg t quint1)
    simp only [t,map_mul,map_neg,map_pow,stretch_X,←pow_mul,p.pc] at h
    apply hD.mul_left_cancel
    unfold t
    linear_combination h
  have h1 := cc_hh 1 (by decide) (by decide)
  have h2 := cc_hh 2 (by decide) (by decide)
  have h3 := cc_hh 3 (by decide) (by decide)
  have t1 : constantCoeff (t (hh 1)) = 1 := by
    simpa [t, ← coeff_zero_eq_constantCoeff, coeff_stretch] using h1
  have t2 : constantCoeff (t (hh 2)) = 1 := by
    simpa [t, ← coeff_zero_eq_constantCoeff, coeff_stretch] using h2
  have hku : ∃ u : PS, constantCoeff u=0 ∧ p.k*red u=1 := by
    let a : PS := -(X^168 * hh 1^3)
    let b : PS := hh 3 * hh 2^2
    have hb : constantCoeff b = 1 := by simp [b,h2,h3]
    obtain ⟨u,h0,hu⟩ := ratio red a b hb
    refine ⟨u,h0.trans (by simp [a]),?_⟩
    apply (hU b (by rw [hb]; decide)).mul_right_cancel
    rw [mul_assoc,hu,one_mul]
    unfold a b
    rw [map_neg,map_mul,map_pow,map_pow,map_mul,map_pow]
    have A2 := congrArg (fun z : R => z^2) A
    dsimp only at A2
    linear_combination red (hh 3)*A2 -
      p.k*(red X)^96*(red (hh 1))^2*D +
      (red X)^96*(red (hh 1))^2*red (hh 3)*p.hk
  have hx : ∃ y : PS, constantCoeff y=1 ∧ red y=p.x := by
    let a : PS := (t (hh 1))*hh 2^3
    let b : PS := (t (hh 2))*hh 1^3
    have hb : constantCoeff b = 1 := by simp [b,h1,t2]
    obtain ⟨y,h0,hy⟩ := ratio red a b hb
    refine ⟨y,h0.trans (by simp [a,h2,t1]),?_⟩
    apply (hU b (by rw [hb]; decide)).mul_right_cancel
    rw [hy]
    unfold a b
    rw [map_mul,map_pow,map_mul,map_pow]
    have A3 := congrArg (fun z : R => z^3) A
    dsimp only at A3
    linear_combination red (t (hh 1))*A3 -
      p.x*(red (hh 1))^3*C +
      (red X)^144*(red (hh 1))^3*red (t (hh 1))*p.hx
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Leading.unit_rows red hU p.k p.x hku hx <;> decide +kernel

end MST87.Seven
