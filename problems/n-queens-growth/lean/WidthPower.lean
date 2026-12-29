import Tilt
import Sharp

/-! An elementary eventual comparison of any fixed power of the
logarithmic width against the board parameter. -/
namespace QueensGrowth

private theorem power_step {d n : Nat} (large : 4*d ≤ n) :
    3*(n+1+2)^d ≤ 4*(n+2)^d := by
  have a := QueensAzuma.power_upper (n+2) 1 d
  rw [Nat.mul_one,show n+2+1 = n+1+2 by omega] at a
  have b := Nat.mul_le_mul_right ((n+1+2)^d) (show 4*d ≤ n+1+2 by omega)
  rw [Nat.mul_assoc 4] at b
  apply Nat.le_of_mul_le_mul_left (c := n+1+2) _ (by omega)
  rw [Nat.mul_left_comm _ 3,Nat.mul_left_comm _ 4]
  omega

private theorem geometric_domination (d t : Nat) :
    (t+2)*(4*d+t+2)^d ≤ (2*(4*d+2)^d)*2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc (4*d) t 1,Nat.pow_succ _ t,← Nat.mul_assoc _ (2^t)]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ ih)
    apply Nat.le_of_mul_le_mul_left (c := 3) _ (by decide)
    calc
      _ = (t+1+2)*(3*(4*d+t+1+2)^d) := by ac_rfl
      _ ≤ (t+1+2)*(4*(4*d+t+2)^d) :=
        Nat.mul_le_mul_left _ (power_step (Nat.le_add_right _ _))
      _ = ((t+1+2)*4)*(4*d+t+2)^d := by ac_rfl
      _ ≤ (3*(t+2)*2)*(4*d+t+2)^d := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl

theorem width_eventually (d : Nat) : Eventually (fun k => width k ^ d ≤ k) := by
  refine ⟨2^(4*d + 2*(4*d+2)^d),?_⟩
  intro k hk
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk)
  have large := (Nat.le_log2 nz).mpr hk
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le
    (Nat.le_trans (Nat.le_add_right _ _) large)
  have h : 2*(4*d+2)^d ≤ t+2 := by omega
  unfold width
  rw [ht]
  have cmp : (4*d+t+2)^d ≤ 2^t := by
    apply Nat.le_of_mul_le_mul_left (c := t+2) _ (by omega)
    exact Nat.le_trans (geometric_domination d t) (Nat.mul_le_mul_right _ h)
  exact Nat.le_trans cmp (Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (show t ≤ k.log2 by omega)) (Nat.log2_self_le nz))

#print axioms width_eventually
end QueensGrowth
