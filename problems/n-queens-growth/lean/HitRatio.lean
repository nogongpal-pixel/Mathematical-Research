import VertexControl

/-! Converting additive errors in a common integer scale to a
normalizer check and the vertex hazard ratio. -/
namespace QueensGreedy

private theorem width_error {W M E j : Nat} (hw : 2 ≤ W) (tol : 8*W^16*E ≤ M)
    (hj : j ≤ 16) : W^j * E ≤ M :=
  Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.pow_le_pow_right (by omega) hj) (Nat.le_mul_of_pos_left _ (by decide)))) tol

theorem normal_ratio {W M E N : Nat} (hw : 2 ≤ W) (tol : 8*W^16*E ≤ M)
    (low : M ≤ N + E) (up : N ≤ M + E) :
    (W-1)*M ≤ W*N ∧ W^4*N ≤ (W^4+1)*M := by
  constructor
  · have h := Nat.mul_le_mul_left W low
    rw [Nat.mul_add] at h
    have bound := width_error hw tol (show 1 ≤ 16 by decide)
    rw [Nat.pow_one] at bound
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  · have h := Nat.mul_le_mul_left (W^4) up
    rw [Nat.mul_add] at h
    have bound := width_error hw tol (show 4 ≤ 16 by decide)
    rw [Nat.succ_mul]
    omega

theorem hit_ratio {W k R M E a Z X Y P h : Nat} (hw : 2 ≤ W) (hr : 0 < R)
    (reach : k ≤ R*W^2) (hp : 0 < M) (tol : 8*W^16*E ≤ M) (low : M ≤ a*Z+E)
    (size : R*P ≤ X) (y : Y ≤ P) (up : a*(X*h) ≤ M*Y+P*E) :
    HitBound (2*(k*W^14)) 1 Z h X Y := by
  have small : E ≤ W^16*E := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  rw [Nat.mul_assoc 8] at tol
  have reserve : 4*(W^16*E) ≤ a*Z := by omega
  have ap : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*Z by omega)
  have estimate : a*(X*h) ≤ a*Z*Y + 2*(P*E) := by
    have cmp := Nat.mul_le_mul_right Y low
    rw [Nat.add_mul] at cmp
    have extra := Nat.mul_le_mul_right E y
    rw [Nat.mul_comm Y E] at extra
    omega
  have err : 2*(P*E) * (2*(k*W^14)) ≤ X*(a*Z) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hr
    calc
      _ ≤ 2*(P*E) * (2*(((1+r)*W^2)*W^14)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ reach))
      _ = (1+r)*P * (4*(W^16*E)) := by
        rw [show (16:Nat) = 2+14 by rfl,Nat.pow_add,show (4:Nat)=2*2 by rfl]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul size reserve
  unfold HitBound
  rw [Nat.mul_one]
  apply Nat.le_of_mul_le_mul_left _ ap
  calc
    _ = (a*(X*h))*(2*(k*W^14)) := by ac_rfl
    _ ≤ (a*Z*Y+2*(P*E))*(2*(k*W^14)) := Nat.mul_le_mul_right _ estimate
    _ ≤ a*Z*Y*(2*(k*W^14)) + X*(a*Z) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left err _
    _ = _ := by rw [Nat.mul_add Z,Nat.mul_add a]; ac_rfl

#print axioms normal_ratio
#print axioms hit_ratio
end QueensGreedy
