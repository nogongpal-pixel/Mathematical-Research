import PPPfaffNineMoments
import PPPfaffEightMoments

namespace Four.Tower.PrimePower.Pfaff
open Finset Centered
variable {p : ℕ} [hp : Fact p.Prime]

theorem weighted_red {a b : ℚ} {x y : R p} (h5 : 5<p)
    (ha : Reduced p a x) (hb : Reduced p b y) :
    Reduced p ((3*a-b)/2) ((3*x-y)*(2:R p)⁻¹) := by
  have red := Reduced.add hp.out (reduced_mul (Short.red_nat (p:=p) 3) ha)
    (reduced_mul (Short.red_int (p:=p) (-1)) hb)
  have ar := invDen (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  simpa [neg_one_mul,div_eq_mul_inv,sub_eq_add_neg] using reduced_mul red ar

theorem nine_branch_bernoulli (h5 : 5 < p) {z : R p}
    (w : Reduced p (3*((3*(q9Num true (Centre.Q p)/q9Den true (Centre.Q p)) -
      q9Num false (Centre.Q p)/q9Den false (Centre.Q p))/2)) z) :
    4*z=12-7*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  have r := weighted_red h5 (branch9_reduced true h5) (branch9_reduced false h5)
  have he := w.unique hp.out (reduced_mul (Short.red_nat (p:=p) 3) r)
  rw [he]
  have h2 : IsUnit (2:R p) := by simpa using Harmonic.cast_unit hp.out 2 (by omega) (by omega)
  linear_combination (norm:=ring_nf) mean9_bernoulli h5 +
    6*(3*branch9 p true-branch9 p false)*ZMod.mul_inv_of_unit _ h2

theorem eight_branch_bernoulli (h5 : 5 < p) {z : R p}
    (w : Reduced p ((3*(q8Num true (Centre.Q p)/q8Den true (Centre.Q p)) -
      q8Num false (Centre.Q p)/q8Den false (Centre.Q p))/2) z) :
    12*z=12+91*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  have he := w.unique hp.out (weighted_red h5 (branch8_reduced true h5) (branch8_reduced false h5))
  rw [he]
  have h2 : IsUnit (2:R p) := by simpa using Harmonic.cast_unit hp.out 2 (by omega) (by omega)
  linear_combination mean8_bernoulli h5 +
    6*(3*branch8 p true-branch8 p false)*ZMod.mul_inv_of_unit _ h2

end Four.Tower.PrimePower.Pfaff
