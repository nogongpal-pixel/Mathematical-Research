import MST87.Twist
import MST87.Rigidity
namespace MST87
open PowerSeries
noncomputable section

theorem phi_prod (d : ℕ) (hd : 0 < d) :
    phi d * F d^2 * F (4*d)^2 = F (2*d)^5 := by
  have h : phi 1 * F 1^2 * F 4^2 = F 2^5 := by
    apply mul_right_cancel₀ (FC 2)
    calc
      _ = (phi 1 * F 2) * F 1^2 * F 4^2 := by ring
      _ = (F 1 * negq (F 1) * F 4)^2 := by rw [phi_gauss]; ring
      _ = _ := by rw [F_twist]; ring
  simpa only [map_mul,map_pow,stretch_F d hd 1 (by decide),stretch_F d hd 2 (by decide),
    stretch_F d hd 4 (by decide), stretch_phi d hd 1 (by decide), mul_one,
    Nat.mul_comm d 2, Nat.mul_comm d 4] using congrArg (stretch d hd) h

theorem even_gen (i : ℕ) (hi : 0 < i) : phi i + theta i = 2 * phi (4*i) := by
  simpa only [map_mul,map_add,map_ofNat,stretch_phi i hi 1 (by decide),
    stretch_theta i hi 1 (by decide),stretch_phi i hi 4 (by decide),mul_one,
    Nat.mul_comm i 4] using congrArg (stretch i hi) theta_even

theorem odd_gen (i : ℕ) (hi : 0 < i) :
    phi i - theta i = 4 * X^i * psi (8*i) := by
  simpa only [map_mul,map_sub,map_ofNat,stretch_phi i hi 1 (by decide),
    stretch_theta i hi 1 (by decide), stretch_psi i hi 8 (by decide), stretch_X, mul_one,
    Nat.mul_comm i 8] using congrArg (stretch i hi) theta_odd

theorem dup_one : phi 1^2 + theta 1^2 = 2 * phi 2^2 := by
  apply sub_eq_zero.mp
  apply double_rigid _ 1 (-2)
  · norm_num [cc_phi 1 (by decide), cc_phi 2 (by decide), cc_theta 1 (by decide),map_ofNat]
  · simp
  · have h := dup_of_pair (phi 1) (theta 1) (phi 2) (theta 2) (phi 4)
      theta_even ((mul_comm _ _).trans theta_mul_phi_one)
    simp only [dbl,map_sub,map_add,map_pow,map_ofNat,map_mul,stretch_phi 2 (by decide) 1 (by decide),
      stretch_theta 2 (by decide) 1 (by decide),stretch_phi 2 (by decide) 2 (by decide)]
    change (phi 1 ^ 2 + theta 1 ^ 2 - 2 * phi 2 ^ 2)*1 =
      (phi 2 ^ 2 + theta 2 ^ 2 - 2 * phi 4 ^ 2)*(-2)
    linear_combination h

theorem psi_sq (d : ℕ) (hd : 0 < d) : psi d ^ 2 = phi d * psi (2*d) := by
  have h8 : psi 8^2 = phi 8 * psi 16 :=
    psi_aux _ _ _ _ _ _ _ X X_ne_zero dup_one ((mul_comm _ _).trans theta_mul_phi_one)
      theta_odd (odd_gen 2 (by decide)) (even_gen 2 (by decide))
  have h1 : psi 1 ^ 2 = phi 1 * psi 2 := by
    apply stretch_inj 8 (by decide)
    rw [map_pow,map_mul,stretch_psi _ _ _ (by decide),stretch_psi _ _ _ (by decide),
      stretch_phi _ _ _ (by decide)]
    exact h8
  simpa only [map_pow,map_mul,stretch_psi d hd 1 (by decide),stretch_psi d hd 2 (by decide),
    stretch_phi d hd 1 (by decide),mul_one,Nat.mul_comm d 2] using congrArg (stretch d hd) h1

theorem psi_prod (d : ℕ) (hd : 0 < d) : psi d * F d = F (2*d)^2 := by
  have h1 : psi 1 * F 1 = F 2^2 := by
    apply sub_eq_zero.mp
    apply double_rigid _ ((psi 1*F 1 + F 2^2)*F 2) (phi 1 * F 1^2)
    · simp
    · norm_num
    · simp only [dbl,map_sub,map_mul,map_pow,stretch_psi 2 (by decide) 1 (by decide),
        stretch_F 2 (by decide) 1 (by decide),stretch_F 2 (by decide) 2 (by decide)]
      exact psi_prod_aux _ _ _ _ _ _ (psi_sq 1 (by decide)) (phi_prod 1 (by decide))
  simpa only [map_mul,map_pow,stretch_F d hd 1 (by decide),stretch_F d hd 2 (by decide),
    stretch_psi d hd 1 (by decide),mul_one,Nat.mul_comm d 2] using congrArg (stretch d hd) h1

end
end MST87
