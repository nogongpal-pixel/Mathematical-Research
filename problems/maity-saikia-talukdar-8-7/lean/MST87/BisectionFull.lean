import MST87.CubicProof
import MST87.FourLattice

namespace MST87
noncomputable section
open PowerSeries

namespace Bisection
abbrev T := stretch 3 (by decide)

lemma cubic4 :
    psi 1^4 = T (AA 1^4 + 4 * X * AA 1 * psi 3^3) +
      X * T (4 * AA 1^3 * psi 3 + X * psi 3^4) +
      X^2 * T (6 * AA 1^2 * psi 3^2) := by
  rw [psi_cubic]
  simp only [T,map_add,map_mul,map_pow,map_ofNat,stretch_X,stretch_AA 3 1 (by decide) (by decide),
    stretch_psi 3 (by decide) 3 (by decide)]
  rw [Nat.mul_one, show (3:ℕ)*3=9 by decide]
  ring

lemma take (a b c : PS) (n : ℕ) :
    coeff (3*n+1) (T a + X*T b + X^2*T c) = coeff n b := by
  rw [map_add,map_add,coeff_succ_X_mul,coeff_X_pow_mul']
  simp only [T,coeff_stretch,Nat.mul_div_cancel_left _ (by decide : 0<3),
    if_neg (show ¬3∣3*n+1 by omega), if_pos (dvd_mul_right _ _),zero_add]
  split_ifs <;> omega

end Bisection
open Bisection

theorem A_four : AA 1^3 * psi 3 = psi 1^4 - X*psi 3^4 := by
  ext n
  have h := psi_four n
  nth_rw 1 [cubic4] at h
  rw [take,map_add,mul_assoc (4:PS),show (4:PS) = PowerSeries.C (4:ℤ) by simp,coeff_C_mul] at h
  rw [map_sub]
  omega

namespace Bisection

def u : PS := F 4^4 * F 6^2
def v : PS := X * F 2^2 * F 12^4
def r : PS := F 2^2 * F 4 * F 12
def s : PS := F 4 * F 6^2 * F 12
def H : PS := F 3^3 * r * invOfUnit (F 1) 1
def W : PS := F 1^3 * s * invOfUnit (F 3) 1

lemma h : H * F 1 = F 3^3 * r := by
  rw [H,mul_assoc, invOfUnit_mul _ _ (by simp),mul_one]
lemma w : W * F 3 = F 1^3 * s := by
  rw [W,mul_assoc, invOfUnit_mul _ _ (by simp),mul_one]

lemma hn : negq H * negq (F 1) = negq (F 3)^3 * r := by
  simpa only [r,map_mul,map_pow,show negq (F 2) = _ from negq_F_two 1 (by decide),
    show negq (F 4) = _ from negq_F_two 2 (by decide),show negq (F 12) = _ from negq_F_two 6 (by decide)]
      using congrArg negq h

lemma wn : negq W * negq (F 3) = negq (F 1)^3 * s := by
  simpa only [s,map_mul,map_pow,show negq (F 6) = _ from negq_F_two 3 (by decide),
    show negq (F 4) = _ from negq_F_two 2 (by decide),show negq (F 12) = _ from negq_F_two 6 (by decide)]
      using congrArg negq w

lemma nh : F 1 * negq (F 1) ≠ 0 := left_ne_zero_of_mul (F_twist.symm ▸ pow_ne_zero 3 (FC 2))
lemma nw : F 3 * negq (F 3) ≠ 0 := left_ne_zero_of_mul (F_twist_three.symm ▸ pow_ne_zero 3 (FC 6))

lemma h_minus : H - negq H = 2*v := by
  apply mul_right_cancel₀ nh
  calc
    _ = (H * F 1)*negq (F 1) - (negq H * negq (F 1))*F 1 := by ring
    _ = (F 3^3 * negq (F 1) - negq (F 3)^3 * F 1) * F 4 * (F 2^2 * F 12) := by rw [h,hn,r];ring
    _ = _ := by rw [h_odd,v];ring

lemma hnorm : H * negq H * F 12 = F 2 * F 4^3 * F 6^9 := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 (FC 2)) (pow_ne_zero 2 (FC 12)))
  calc
    _ = (H * F 1) * (negq H * negq (F 1)) * F 4 * F 12^3 := by rw [← F_twist]; ring
    _ = (F 3 * negq (F 3) * F 12)^3 * r^2 * F 4 := by rw [h,hn]; ring
    _ = _ := by rw [F_twist_three,r];ring

lemma prod4 : AA 2 ^ 3 * psi 6 = psi 2 ^ 4 - X^2*psi 6^4 := by
  simpa only [map_mul,map_sub,map_pow,show stretch 2 (by decide) X = (X:PS)^2 from stretch_X 2 (by decide),stretch_AA 2 1 (by decide) (by decide),
    stretch_psi 2 (by decide) 3 (by decide), stretch_psi 2 (by decide) 1 (by decide)] using
      congrArg (stretch 2 (by decide)) A_four

lemma prod4a : AA 2 ^ 3 * psi 6 * (F 2^4 * F 6^4 * F 12) = F 2 * F 4^3 * F 6^9 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (FC 12))
  calc
    _ = (AA 2 * (F 2 * F 12))^3 * (psi 6 * F 6) * F 2 * F 6^3 := by ring
    _ = _ := by
      rw [show AA 2 * (F 2 * F 12) = F 4 * F 6^2 from AA_clear 2,
        show psi 6 * F 6 = F 12^2 from psi_prod 6 (by decide)]
      ring

lemma prod4b : (psi 2 ^ 4 - X^2*psi 6^4) * (F 2^4 * F 6^4 * F 12) =
    (u^2 - v^2) * F 12 := by
  calc
    _ = ((psi 2 * F 2)^4 * F 6^4 - X^2*(psi 6 * F 6)^4 * F 2^4) * F 12 := by ring
    _ = _ := by
      rw [u,v,show psi 2 * F 2 = F 4^2 from psi_prod 2 (by decide),
        show psi 6 * F 6 = F 12^2 from psi_prod 6 (by decide)]
      ring

lemma h_eq : H = u+v := by
  have h0 : H * negq H = u^2-v^2 := by
    apply mul_right_cancel₀ (FC 12)
    rw [hnorm, ← prod4a, prod4, prod4b]
  have hsq : (H-v)^2 = u^2 := by linear_combination h0 + H*h_minus
  have hc : constantCoeff H = 1 := by simpa [r] using congrArg constantCoeff h
  exact sub_eq_iff_eq_add.mp (sq_constant hsq (by simp [hc,v]) (by simp [u]))

lemma w_plus : W + negq W = 2*u := by
  have e : negq VV * negq (F 1)^3 = negq (F 3) := by
    simpa only [map_mul, map_pow] using congrArg negq VV_clear
  apply mul_right_cancel₀ (mul_ne_zero nw (pow_ne_zero 2 (FC 12)))
  calc
    _ = ((W * F 3) * negq (F 3) + (negq W * negq (F 3)) * F 3) * F 12^2 := by ring
    _ = (F 1^3 * s * (negq VV * negq (F 1)^3) +
      negq (F 1)^3 * s * (VV * F 1^3)) * F 12^2 := by rw [e,VV_clear,w,wn]
    _ = (VV + negq VV) * (F 1 * negq (F 1))^3 * s * F 12^2 := by ring
    _ = _ := by
      apply mul_right_cancel₀ (pow_ne_zero 2 (FC 4))
      calc
        _ = (VV + negq VV) * ((F 1 * negq (F 1) * F 4)^3 * F 12^2) *
              F 6^2 * F 12 := by rw [s];ring
        _ = (VV + negq VV) * (F 2^9 * F 12^2) * F 6^2 * F 12 := by rw [F_twist];ring
        _ = 2 * u * ((F 3 * negq (F 3) * F 12) * F 12) * F 4^2 := by
          rw [secondDissect, F_twist_three,u]
          ring
        _ = _ := by ring

lemma h_w : H * W = r * s * (theta 1 * theta 3) * (F 2 * F 6) := by
  apply mul_right_cancel₀ (mul_ne_zero (FC 1) (FC 3))
  calc
    _ = (H * F 1) * (W * F 3) := by ring
    _ = r * s * (theta 1 * F 2) * (theta 3 * F 6) * (F 1 * F 3) := by
      rw [h,w,show theta 1 * F 2 = F 1^2 from gauss 1 (by decide),
        show theta 3 * F 6 = F 3^2 from gauss 3 (by decide)]
      ring
    _ = _ := by ring

lemma hn_wn : negq H * negq W = r * s * (phi 1 * phi 3) * (F 2 * F 6) := by
  apply mul_right_cancel₀
    (mul_ne_zero (right_ne_zero_of_mul nh) (right_ne_zero_of_mul nw))
  calc
    _ = (negq H * negq (F 1)) * (negq W * negq (F 3)) := by ring
    _ = r * s * (phi 1 * F 2) * (phi 3 * F 6) * (negq (F 1) * negq (F 3)) := by
      rw [hn,wn,phi_gauss,phi_gauss_three]
      ring
    _ = _ := by ring

lemma prod_diff : negq H * negq W - H * W = 4*u*v := by
  calc
    _ = r*s*(phi 1 * phi 3 - theta 1 * theta 3) * (F 2 * F 6) := by rw [h_w,hn_wn];ring
    _ = r*s*(4*X)*(psi 2 * F 2)*(psi 6 * F 6) := by
      rw [show phi 1 * phi 3 - theta 1 * theta 3 = 4*X*psi 2*psi 6 by
        simpa using lattice 1 (by decide)]
      ring
    _ = _ := by
      rw [show psi 2 * F 2 = F 4^2 from psi_prod 2 (by decide),
        show psi 6 * F 6 = F 12^2 from psi_prod 6 (by decide),r,s,u,v]
      ring

lemma w_eq : W = u - 3 * v := by
  have hw : negq W = 2*u-W := by linear_combination w_plus
  have hh : negq H = u-v := by linear_combination h_eq - h_minus
  have hp := prod_diff
  rw [hw,hh,h_eq] at hp
  apply mul_left_cancel₀ (mul_ne_zero two_nz (show u ≠ 0 from
    mul_ne_zero (pow_ne_zero 4 (FC 4)) (pow_ne_zero 2 (FC 6))))
  linear_combination -hp

end Bisection
theorem bisection11 : F 3^3 * (F 2^2 * F 4 * F 12) =
    F 1 * (F 4^4 * F 6^2 + X * F 2^2 * F 12^4) := by
  change F 3^3 * r = F 1 * (u+v)
  rw [← h_eq,← h,mul_comm]

theorem bisection12 : F 1^3 * (F 4 * F 6^2 * F 12) =
    F 3 * (F 4^4 * F 6^2 - 3 * X * F 2^2 * F 12^4) := by
  change F 1^3 * s = F 3 * (u - 3 * X * F 2^2 * F 12^4)
  rw [← w,w_eq,v]
  ring

end
end MST87
