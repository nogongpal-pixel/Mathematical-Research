import MST87.Transform
namespace MST87
open PowerSeries
noncomputable section
namespace Cubic

lemma three_coords (a b c : PS) (h : tr a + r*tr b + r^2*tr c = 0) :
    a = 0 ∧ b = 0 := by
  have v : X^0 * tr a + X^1 * tr ((Cc:PS)*b) + X^2 * tr ((Cc:PS)^2*c) = 0 := by
    simp only [pow_zero,one_mul,pow_one,map_mul,map_pow]
    rw [r] at h
    linear_combination h
  have hp (i : ℕ) (hi : i < 3) :
      (if i=0 then a else 0) + (if i=1 then (Cc:PS)*b else 0) +
        (if i=2 then (Cc:PS)^2*c else 0) = 0 := by
    have hv := congrArg (pick 3 i) v
    have hz : pick 3 i 0 = 0 := by ext n; simp
    rw [pick_add,pick_add,tr,pick_only _ _ _ _ hi (by decide),
      pick_only _ _ _ _ hi (by decide),pick_only _ _ _ _ hi (by decide),hz] at hv
    exact hv
  exact ⟨by simpa using hp 0 (by decide),
    (mul_eq_zero.mp (show (Cc:PS)*b=0 from by simpa using hp 1 (by decide))).resolve_left
      Cc.isUnit.ne_zero⟩

section
variable {R : Type} [CommRing R]

set_option maxHeartbeats 600000 in
lemma rel (t b q h g w : R) (a : w^3 = t*q)
    (e : (1-2*b)*(q-2*w^2)=h*(1-2*w)*q)
    (f : b*(1+w)*q=g*w*(q-2*w^2)) :
    q^2*(h-1+2*t-8*g*t) + w*(q^2*(-h+2*g-1)) +
      w^2*(q*(-2*h*q+2+8*g*t))=0 := by
  linear_combination -(1+w)*q*e - 2*(q-2*w^2)*f - (2*q-8*g*q+8*g*w^2)*a

lemma rel_z (a b q w : R) (c : w^3=a*q) (hq : q=1-2*a)
    (h : (1-4*a)*((1-2*b)*(q-2*w^2))=(1+2*a)*(1-2*w)*q) :
    2*((1-4*a)*b-(w-w^2-a))*(q-2*w^2)=0 := by
  linear_combination -h + 2*w^2*hq + 4*(1-w)*c
end

lemma zeta : r^3 = tr z * q3 := by rw [r_cube,map_mul]

theorem HL : (hU:PS)*L = H := by
  have e := Q_tr
  rw [Q_z,den] at e
  have f := z_tr
  rw [den] at f
  have h := rel (tr z) z q3 hh gg r zeta e f
  have v := three_coords
    ((Q:PS)^2*((hU:PS)-1+2*z-8*(gU:PS)*z))
    ((Q:PS)^2*(-(hU:PS)+2*(gU:PS)-1))
    ((Q:PS)*(-2*(hU:PS)*(Q:PS)+2+8*(gU:PS)*z)) (by
      simp only [map_mul,map_pow,map_add,map_neg,map_sub,map_one,map_ofNat]
      exact h)
  have h0 := (mul_eq_zero.mp v.1).resolve_left (pow_ne_zero 2 Q.isUnit.ne_zero)
  have h1 := (mul_eq_zero.mp v.2).resolve_left (pow_ne_zero 2 Q.isUnit.ne_zero)
  unfold L H
  linear_combination h0 + 4*z*h1

theorem zeta_change : tr L * z = r - r^2 - tr z := by
  have h : (1-4*tr z) * ((1-2*z)*(q3-2*r^2)) = (1+2*tr z)*(1-2*r)*q3 := by
    have v : hh*(1-4*tr z) = 1+2*tr z := by
      simpa only [L,H,map_mul,map_one,map_sub,map_add,map_ofNat] using congrArg tr HL
    rw [← v,← Q_z, ← show den=q3-2*r^2 from rfl, Q_tr]
    ring
  have p := (mul_eq_zero.mp (rel_z _ _ _ _ zeta cq3 h)).resolve_right den_nz
  rw [L,map_sub,map_one,map_mul,map_ofNat]
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left two_nz)

theorem DQ : (D:PS) * tr H = ee * tr L * (Q:PS)*(1-2*r) := by
  have h : hh*tr L=tr H := by rw [hh,← map_mul,HL]
  apply mul_right_cancel₀ den_nz
  rw [← h]
  linear_combination hh*tr L*D_tr - ee*tr L*(1-2*r)*Q_tr

end Cubic

end
end MST87
