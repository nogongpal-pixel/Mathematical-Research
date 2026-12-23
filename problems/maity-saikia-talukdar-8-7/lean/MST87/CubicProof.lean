import MST87.CubicScale
import MST87.BBrec
import MST87.PairRigid
namespace MST87
noncomputable section
open PowerSeries

lemma swap34 (a : PS) :
    stretch 3 (by decide) (sq4 a) = sq4 (stretch 3 (by decide) a) := by
  ext n
  simp only [sq4,coeff_stretch,Nat.div_div_eq_div_mul]
  split_ifs <;> first | rfl | omega

lemma BB_rec3 : BB 3 = AA 24 - X^3 * sq4 (negq (BB 3)) := by
  have e := congrArg (stretch 3 (by decide)) BB_rec
  rw [stretch_BB _ _ _ (by decide),map_sub,stretch_AA _ _ _ (by decide),
    map_mul,stretch_X,swap34,negq_BB_3] at e
  exact e

lemma tC_rec : tC = sq4 (negq tC) - 2 * X * sq8 pC := by
  rw [tC_neg,pC,map_add,map_mul,map_mul,map_ofNat,show sq4 X = X^4 from stretch_X _ _,
    map_add,map_mul,show sq8 X = X^8 from stretch_X _ _]
  have g : theta 9 = phi 36 - 2*X^9*psi 72 := (split_pair 9 (by decide)).2
  rw [tC,g,show sq4 (phi 9) = phi 36 from stretch_phi _ _ _ (by decide),
    show sq8 (AA 3) = AA 24 from stretch_AA _ _ _ (by decide),
    show sq8 (psi 9) = psi 72 from stretch_psi _ _ _ (by decide)]
  linear_combination -2*X*BB_rec3

theorem cubic_pair : theta 1 = tC ∧ psi 1 = pC := by
  refine pair_rigid _ _ _ _ ?_ (cc_psi 1) ?_ ?_ tC_rec ?_ pC_sq
  · simp [tC,cc_theta]
  · simp [pC]
  · rw [theta_twist,show sq4 (phi 1) = phi 4 from stretch_phi _ _ _ (by decide),
      show sq8 (psi 1) = psi 8 from stretch_psi _ _ _ (by decide)]
    exact spl1.2
  · rw [theta_twist,show dbl (psi 1) = psi 2 from stretch_psi _ _ _ (by decide)]
    exact psi_sq 1 (by decide)

theorem theta_cubic : theta 1 = theta 9 - 2 * X * BB 3 := cubic_pair.1
theorem psi_cubic : psi 1 = AA 3 + X * psi 9 := cubic_pair.2

end
end MST87
