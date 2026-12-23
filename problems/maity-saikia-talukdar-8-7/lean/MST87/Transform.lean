import MST87.JExact
import MST87.SecondUnits
namespace MST87
noncomputable section
open PowerSeries
namespace Cubic
abbrev q3 : PS := tr (Q:PS)
abbrev den : PS := q3 - 2*r^2
abbrev hh : PS := tr (hU:PS)
abbrev gg : PS := tr (gU:PS)
abbrev ee : PS := tr ((E/Cc^2:U):PS)
lemma th_nz (d : ℕ) (hd : 0 < d) : theta d ≠ 0 := by
  rw [theta_U d hd]
  exact (th d).isUnit.ne_zero
lemma q3_nz : q3 ≠ 0 := (trU Q).isUnit.ne_zero
lemma cq3 : q3 = 1-2*tr z := by
  rw [q3,Q_z,map_sub,map_one,map_mul,map_ofNat]
lemma cc_z : constantCoeff z = 0 := by simp [z]
lemma cc_r : constantCoeff r = 0 := by simp [r]
lemma cc_tz : constantCoeff (tr z) = 0 := by
  rw [← coeff_zero_eq_constantCoeff,tr,coeff_stretch]
  simp [cc_z]
lemma den_nz : den ≠ 0 := by
  intro e
  have h := congrArg constantCoeff e
  simp [den,cq3,cc_tz,cc_r] at h

lemma Q_tr : (Q:PS)*den = hh*(1-2*r)*q3 := by
  apply mul_right_cancel₀ (mul_ne_zero (th_nz 18 (by decide)) (th_nz 9 (by decide)))
  have h : theta 2 * q3 = theta 18 * den := tr_theta2
  have g : (Q:PS)*theta 2*theta 9 = hh*theta 18*(theta 9*(1-2*r)) := by
    rw [← tr_theta]
    exact tr_hU
  linear_combination q3 * g - (Q:PS)*theta 9 * h

lemma z_tr : z*(1+r)*q3 = gg*r*den := by
  have nz : AA 3 ≠ 0 := by rw [AA_U]; exact (au 3).isUnit.ne_zero
  apply mul_right_cancel₀ (mul_ne_zero nz (th_nz 18 (by decide)))
  have h : theta 2 * q3 = theta 18 * den := tr_theta2
  have g : (Z:PS)*(AA 3*(1+r))*theta 18 = gg*tr (Cc:PS)*theta 2*AA 3 := by
    rw [← tr_psi]
    exact tr_gU
  rw [z,r]
  rw [r] at g
  linear_combination X*q3*g + X*gg*tr (Cc:PS)*AA 3*h

lemma D_tr : (D:PS)*den = ee*q3*(1-2*r)^2 := by
  apply mul_right_cancel₀ (mul_ne_zero (th_nz 18 (by decide))
    (pow_ne_zero 2 (th_nz 9 (by decide))))
  have h : theta 2 * q3 = theta 18 * den := tr_theta2
  have g : (D:PS)*theta 2*theta 9^2 = ee * theta 18 * (theta 9*(1-2*r))^2 := by
    rw [← tr_theta]
    exact tr_dU
  linear_combination q3*g - (D:PS)*theta 9^2*h
end Cubic

end
end MST87
