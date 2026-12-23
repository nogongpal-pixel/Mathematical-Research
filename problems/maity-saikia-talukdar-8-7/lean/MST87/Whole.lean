import MST87.Stretch
import MST87.Parity
namespace MST87
noncomputable section
open PowerSeries KS.Jacobi

def TT : PS := mk t
def VV : PS := F 3 * invOfUnit (F 1 ^ 3) 1
def JJ : PS := mk fun n => coeff n (J n)

lemma agF (n d : ℕ) (hd : 0 < d) : Agree n (F d) (f n d) :=
  fun _ h => F_stable hd h

theorem TT_clear : TT * (F 1 * F 2) = F 3 := by
  ext n
  have H : Agree n TT (T n) := fun k hk => (coeff_mk _ _).trans (t_stabilizes hk).symm
  exact ((H.mul ((agF n 1 (by decide)).mul (agF n 2 (by decide)))) n le_rfl).trans
    ((congrArg (coeff n) (T_clear n)).trans (F_stable (by decide) le_rfl).symm)

theorem VV_clear : VV * F 1 ^ 3 = F 3 := by
  rw [VV,mul_assoc,invOfUnit_mul _ _ (by simp),mul_one]

theorem JJ_clear : JJ * (F 1 ^ 9 * F 4 * F 6 ^ 3) = F 2 ^ 8 * F 3 ^ 3 * F 12 := by
  ext n
  have H : Agree n JJ (J n) := fun k hk => (coeff_mk _ _).trans (J_stable k n hk).symm
  have L := (((agF n 1 (by decide)).pow 9).mul (agF n 4 (by decide))).mul ((agF n 6 (by decide)).pow 3)
  have R := (((agF n 2 (by decide)).pow 8).mul ((agF n 3 (by decide)).pow 3)).mul (agF n 12 (by decide))
  exact ((H.mul L) n le_rfl).trans ((congrArg (coeff n) (J_clear n)).trans (R n le_rfl).symm)

end
end MST87
