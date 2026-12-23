import MST87.Projection
namespace MST87
noncomputable section
open PowerSeries
namespace Cubic
def hU := u 2^9 * u 3^2 * u 12 / (u 1^6 * u 4^3 * u 6^3)
def gU := u 3 * u 4^3 / (u 1^3 * u 12)
def H : PS := 1+2*z
def L : PS := 1-4*z

lemma tr_u (i : ℕ) (hi : 0 < i) : trU (u i) = u (3*i) := tu 3 i (by decide) hi

macro "cubic_calc" : tactic => `(tactic|
  (simp only [map_pow,map_mul,map_div, tr_u 1 (by decide), tr_u 2 (by decide),
      tr_u 3 (by decide), tr_u 4 (by decide), tr_u 6 (by decide), tr_u 12 (by decide)]
   norm_num
   unit_calc))

theorem hU_id : Q * th 2 * th 9 = trU hU * th 18 * th 1 := by
  unfold hU Q th
  cubic_calc

theorem gU_id : Z * ps 1 * th 18 = trU gU * trU Cc * th 2 * au 3 := by
  unfold gU Z Cc ps th au
  cubic_calc

theorem dU_id :
    D * th 2 * th 9^2 = trU (E/Cc^2) * th 18 * th 1^2 := by
  unfold D E Cc th
  cubic_calc

lemma tr_hU : ↑Q * theta 2 * theta 9 = tr (hU:PS) * theta 18 * theta 1 := by
  simpa only [Units.val_mul,← val_tr,← theta_U 18 (by decide),← theta_U 1 (by decide),
    ← theta_U 9 (by decide),← theta_U 2 (by decide)] using congrArg Units.val hU_id

lemma tr_gU : ↑Z * psi 1 * theta 18 = tr (gU:PS) * tr (Cc:PS) * theta 2 * AA 3 := by
  simpa only [Units.val_mul,← val_tr,← theta_U 18 (by decide),← psi_U 1 (by decide),
    ← theta_U 2 (by decide),← AA_U] using congrArg Units.val gU_id

lemma tr_dU : ↑D * theta 2 * theta 9^2 = tr ((E/Cc^2 : U) : PS) * theta 18 * theta 1^2 := by
  simpa only [Units.val_mul,Units.val_pow_eq_pow_val,← val_tr,← theta_U 18 (by decide),
    ← theta_U 1 (by decide),← theta_U 9 (by decide),← theta_U 2 (by decide)] using
    congrArg Units.val dU_id
end Cubic

end
end MST87
