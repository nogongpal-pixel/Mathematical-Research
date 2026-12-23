import MST87.CubicLink
import MST87.Bisection
namespace MST87
open PowerSeries
noncomputable section

theorem stretch_AA (i d : ℕ) (hi : 0 < i) (hd : 0 < d) :
    stretch i hi (AA d) = AA (i*d) := by
  apply mul_right_cancel₀ (mul_ne_zero (FC (i*d)) (FC (6*(i*d))))
  rw [AA_clear]
  have h := congrArg (stretch i hi) (AA_clear d)
  rw [map_mul,map_mul,map_mul,map_pow,stretch_F i hi d hd,
    stretch_F i hi (2*d) (by omega),stretch_F i hi (3*d) (by omega),
    stretch_F i hi (6*d) (by omega)] at h
  simpa only [Nat.mul_left_comm i 2,Nat.mul_left_comm i 3,Nat.mul_left_comm i 6] using h

theorem stretch_BB (i d : ℕ) (hi : 0 < i) (hd : 0 < d) :
    stretch i hi (BB d) = BB (i*d) := by
  apply mul_right_cancel₀ (mul_ne_zero (FC (2*(i*d))) (FC (3*(i*d))))
  rw [BB_clear]
  have h := congrArg (stretch i hi) (BB_clear d)
  rw [map_mul,map_mul,map_mul,map_pow,stretch_F i hi d hd,
    stretch_F i hi (2*d) (by omega),stretch_F i hi (3*d) (by omega),
    stretch_F i hi (6*d) (by omega)] at h
  simpa only [Nat.mul_left_comm i 2,Nat.mul_left_comm i 3,Nat.mul_left_comm i 6] using h

lemma negq_theta_9 : negq (theta 9) = phi 9 := by
  have h := congrArg (stretch 3 (by decide)) (congrArg (stretch 3 (by decide)) theta_twist)
  simpa only [negq_stretch_three,stretch_theta 3 (by decide) 1 (by decide),
    stretch_phi 3 (by decide) 1 (by decide),mul_one,stretch_theta 3 (by decide) 3 (by decide),
    stretch_phi 3 (by decide) 3 (by decide)] using h

lemma negq_BB_3 : stretch 3 (by decide) (negq (BB 1)) = negq (BB 3) := by
  rw [negq_stretch_three, stretch_BB _ _ _ (by decide), mul_one]

lemma link_3 : AA 3 * psi 9 = negq (BB 3) * AA 6 := by
  simpa only [map_mul,negq_BB_3,stretch_AA 3 1 (by decide) (by decide),
    stretch_AA 3 2 (by decide) (by decide),stretch_psi 3 (by decide) 3 (by decide)] using
    congrArg (stretch 3 (by decide)) link_A

lemma link_3b : AA 3^2 = phi 9 * AA 6 + 2*X^3*negq (BB 3)*psi 18 := by
  have h := congrArg (stretch 3 (by decide)) (link_B h_odd)
  rw [map_pow,map_add,map_mul,map_mul,map_mul,map_mul,map_ofNat,stretch_X,negq_BB_3,
    stretch_AA 3 1 (by decide) (by decide),stretch_AA 3 2 (by decide) (by decide),
    stretch_psi 3 (by decide) 6 (by decide),stretch_phi 3 (by decide) 3 (by decide)] at h
  exact h

def tC : PS := theta 9 - 2 * X * BB 3
def pC : PS := AA 3 + X * psi 9

lemma tC_neg : negq tC = phi 9 + 2 * X * negq (BB 3) := by
  rw [tC,map_sub,map_mul,map_mul,map_ofNat,rescale_neg_one_X, negq_theta_9]
  ring

lemma pC_sq : pC^2 = negq tC * dbl pC := by
  rw [tC_neg,pC,dbl,map_add,map_mul,stretch_X,stretch_AA _ _ _ (by decide),
    stretch_psi _ _ _ (by decide),add_sq,link_3b]
  change _ = _ * (AA 6 + X^2*psi 18)
  have h9 : psi 9 ^ 2 = phi 9 * psi 18 := psi_sq 9 (by decide)
  linear_combination 2*X*link_3 + X^2*h9

end
end MST87
