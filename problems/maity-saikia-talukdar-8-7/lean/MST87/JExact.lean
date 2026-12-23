import MST87.Units
namespace MST87
noncomputable section
open PowerSeries
namespace Cubic

private def mU := u 2 ^ 3 / (u 1 * u 4)
private def nU := u 6 ^ 3 / (u 3 * u 12)
private def aU := u 3 ^ 3 * mU * u 4

private lemma neg_f1 : negq (F 1) = (mU : PS) :=
  val_frac (u 2 ^ 3) (u 1 * u 4) (by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mul, val_u, mul_left_comm, mul_assoc,
      mul_comm] using F_twist)

private lemma neg_f3 : negq (F 3) = (nU : PS) :=
  val_frac (u 6 ^ 3) (u 3 * u 12) (by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mul, val_u, mul_left_comm, mul_assoc,
      mul_comm] using F_twist_three)

private lemma Qm : Q * aU = nU ^ 3 * u 1 * u 4 := by
  simp only [Q,aU,mU,nU]
  unit_calc

private lemma Zm : Z * aU = u 12 ^ 3 * (u 1 * mU) := by
  simp only [Z,aU]
  unit_calc

theorem Q_z : (Q : PS) = 1-2*z := by
  apply (Units.mul_left_inj aU).mp
  rw [← Units.val_mul, Qm, sub_mul, one_mul, z, mul_assoc 2, mul_assoc X, ← Units.val_mul, Zm]
  simp only [aU, Units.val_mul, Units.val_pow_eq_pow_val, val_u, ← neg_f1, ← neg_f3]
  linear_combination -h_odd

private def jU := u 2^8*u 3^3*u 12 / (u 1^9*u 4*u 6^3)
private def cU := u 3^3*u 12/u 6^3

private lemma JJval : JJ = (jU : PS) :=
  val_frac _ _ (by simpa only [Units.val_mul, Units.val_pow_eq_pow_val, val_u] using JJ_clear)

private lemma zz (d : ℕ) (hd : 0<d) : trU (u d) = u (3*d) :=
  tu 3 d (by decide) hd

private lemma in_tr : trU Cc * th 9 = bu 3 := by
  simp only [Cc, th, bu, map_mul, map_pow, map_div, zz 1 (by decide), zz 2 (by decide),
    zz 3 (by decide), zz 6 (by decide)]
  norm_num
  unit_calc

private lemma in_psi : trU Cc * au 3 = ps 9 := by
  simp only [Cc, au, ps, map_mul, map_pow, map_div, zz 1 (by decide), zz 2 (by decide),
    zz 3 (by decide), zz 6 (by decide)]
  norm_num
  unit_calc

private lemma in_dbl : (trU Cc)^2 * th 18 = bu 6 * trU Q := by
  simp only [Cc, Q, bu, th, map_mul, map_pow, map_div, zz 1 (by decide), zz 2 (by decide),
    zz 3 (by decide), zz 4 (by decide), zz 6 (by decide), zz 12 (by decide)]
  norm_num
  unit_calc

private lemma mul_theta : tr (Cc : PS) * theta 9 = BB 3 := by
  rw [val_tr, theta_U 9 (by decide), BB_U, ← Units.val_mul, in_tr]

private lemma mul_psi : tr (Cc : PS) * AA 3 = psi 9 := by
  rw [val_tr, AA_U, psi_U 9 (by decide), ← Units.val_mul, in_psi]

private lemma mul_theta2 : tr (Cc : PS)^2 * theta 18 = BB 6 * tr (Q : PS) := by
  rw [val_tr, theta_U 18 (by decide), BB_U, val_tr, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← Units.val_mul, in_dbl]

theorem tr_theta : theta 1 = theta 9*(1-2*r) := by
  rw [theta_cubic, ← mul_theta, r]
  ring

theorem tr_psi : psi 1 = AA 3*(1+r) := by
  rw [psi_cubic, ← mul_psi, r]
  ring

private lemma second_cube : theta 2 = theta 18 - 2 * X^2 * BB 6 := by
  simpa only [dbl, map_sub, map_mul, map_ofNat, stretch_X, stretch_theta 2 (by decide) 1 (by decide),
    stretch_theta 2 (by decide) 9 (by decide), stretch_BB 2 3 (by decide) (by decide)] using
    congrArg dbl theta_cubic

theorem tr_theta2 : theta 2 * tr (Q:PS) = theta 18 * (tr (Q:PS)-2*r^2) := by
  rw [second_cube, r]
  linear_combination 2 * X^2 * mul_theta2

private lemma J_coreU : jU * th 1 ^ 4 = ps 1 * th 2 * cU := by
  norm_num [jU,th,ps,cU]
  unit_calc

private lemma J_rhsU : trU (D / Cc ^ 2) * th 9 ^ 4 = au 3 * th 18 * cU := by
  simp only [D, Cc, au, th, cU, map_mul, map_pow, map_div, zz 1 (by decide), zz 2 (by decide),
    zz 3 (by decide), zz 4 (by decide), zz 6 (by decide), zz 12 (by decide)]
  norm_num
  unit_calc

private lemma J_core : JJ * theta 1 ^ 4 = psi 1 * theta 2 * (cU : PS) := by
  rw [JJval,theta_U 1 (by decide),psi_U 1 (by decide),theta_U 2 (by decide),
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, J_coreU]

private lemma J_rhs : tr ((D/Cc^2 : U):PS) * theta 9 ^ 4 = AA 3 * theta 18 * (cU:PS) := by
  rw [val_tr, theta_U 9 (by decide), AA_U, theta_U 18 (by decide),
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, J_rhsU]

theorem J_exact : JJ * (1 - 2*r)^4 * tr (Q : PS) =
    tr ((D/Cc^2 : U) : PS) * (1+r) * (tr (Q:PS)-2*r^2) := by
  apply mul_right_cancel₀ (pow_ne_zero 4 (show theta 9 ≠ 0 by
    rw [theta_U 9 (by decide)]; exact Units.ne_zero _))
  calc
    _ = JJ * (theta 9 * (1 - 2*r))^4 * tr (Q:PS) := by ring
    _ = psi 1 * theta 2 * (cU:PS) * tr (Q:PS) := by rw [← tr_theta, J_core]
    _ = AA 3 * (theta 2 * tr (Q:PS)) * (cU:PS) * (1+r) := by rw [tr_psi]; ring
    _ = AA 3 * theta 18 * (cU:PS) * (1+r) * (tr (Q:PS)-2*r^2) := by rw [tr_theta2]; ring
    _ = _ := by rw [← J_rhs]; ring
end Cubic
end
end MST87
