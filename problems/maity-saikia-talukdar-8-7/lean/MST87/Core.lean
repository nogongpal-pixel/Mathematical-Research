import MST87.Duplication
import MST87.Lattice
import MST87.RingIdentities
namespace MST87
open PowerSeries
noncomputable section

lemma two_nz : (2:PS) ≠ 0 := by
  intro h
  have he := congrArg constantCoeff h
  norm_num [map_ofNat] at he

lemma sq_constant {a b : PS} (h : a^2=b^2) (ha : constantCoeff a = 1)
    (hb : constantCoeff b = 1) : a=b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact e
  · rw [e,map_neg,hb] at ha
    contradiction

theorem split_pair (i : ℕ) (hi : 0 < i) :
    phi i = phi (4*i) + 2*X^i*psi (8*i) ∧ theta i = phi (4*i)-2*X^i*psi (8*i) := by
  constructor
  · apply mul_left_cancel₀ two_nz
    linear_combination even_gen i hi + odd_gen i hi
  · apply mul_left_cancel₀ two_nz
    linear_combination even_gen i hi - odd_gen i hi

lemma spl1 : phi 1 = phi 4 + 2*X*psi 8 ∧ theta 1 = phi 4-2*X*psi 8 := by
  simpa using split_pair 1 (by decide)

lemma spl3 : phi 3 = phi 12 + 2*X^3*psi 24 ∧ theta 3 = phi 12-2*X^3*psi 24 :=
  split_pair 3 (by decide)

lemma uv_main : phi 4*phi 12-4*X^4*psi 8*psi 24=theta 4*theta 12 :=
  by
    have h : phi 4*phi 12 - theta 4*theta 12 = 4*X^4*psi 8*psi 24 := lattice 4 (by decide)
    linear_combination h

theorem firstCore : phi 1 * theta 3 + theta 1 * phi 3 = 2 * (theta 4 * theta 12) := by
  rw [spl1.1,spl1.2,spl3.1,spl3.2,← uv_main]
  ring

theorem bc_ad : psi 8*phi 12 + X^2*phi 4*psi 24 = psi 2*psi 6 := by
  have h : phi 1 * phi 3 - theta 1 * theta 3 = 4 * X * psi 2 * psi 6 := by
    simpa using lattice 1 (by decide)
  rw [spl1.1,spl1.2,spl3.1,spl3.2] at h
  apply mul_left_cancel₀ (mul_ne_zero (show (4:PS) ≠ 0 from
    (show (2:PS)*2=4 by norm_num) ▸ mul_ne_zero two_nz two_nz) X_ne_zero)
  linear_combination h

theorem main_product :
    (theta 4 * theta 12) * (psi 8*phi 12-X^2*phi 4*psi 24) =
      theta 2*theta 6*(psi 8*phi 12+X^2*phi 4*psi 24) := by
  have hp : (psi 8*phi 12 + X^2*phi 4*psi 24)^2 =
      phi 2*phi 6*(psi 4*psi 12) := by
    rw [bc_ad,mul_pow,psi_sq 2 (by decide),psi_sq 6 (by decide)]
    change phi 2 * psi 4 * (phi 6 * psi 12) = _
    ring
  have hv := ringA _ _ _ _ X (theta 2) (theta 6) _ _ _ _ hp
    (psi_sq 4 (by decide)).symm (psi_sq 12 (by decide)).symm (lattice 2 (by decide))
  apply sq_constant
  · rw [mul_pow,mul_pow (theta 4),hv,mul_pow (theta 2 * theta 6),hp,
      show theta 4^2=theta 2*phi 2 from (theta_mul_phi 2 (by decide)).symm,
      show theta 12^2=theta 6*phi 6 from (theta_mul_phi 6 (by decide)).symm]
    ring
  · simp [cc_theta,cc_phi]
  · simp [cc_theta,cc_phi]

theorem firstKey : (theta 4 * theta 12 - theta 2 * theta 6) * (psi 2 * psi 6) =
    2 * X^2 * phi 4 * psi 24 * (theta 4 * theta 12) := by
  rw [← bc_ad]
  exact ringB _ _ _ _ _ _ _ _ main_product

end
end MST87
