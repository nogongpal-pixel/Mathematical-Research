import DK.Pos

/-! Coefficientwise bounds for products indexed by intervals. -/
noncomputable section
namespace DK
open Finset

private theorem plus_tail (a l : ℕ) :
    plus a (l+1) = plus a l * (1+q^(a+l)) := by
  simp only [plus, prod_range_succ]

private theorem plus_head (a l : ℕ) :
    plus a (l+1) = (1+q^a)*plus (a+1) l := by
  simp only [plus, prod_range_succ', Nat.add_zero, Nat.add_right_comm a 1, ← Nat.add_assoc, mul_comm]

private theorem plus_sub_one (a l : ℕ) : Pos (plus a l - 1) := by
  induction l with
  | zero => simpa [plus] using pos_zero
  | succ l ih =>
    rw [plus_tail, mul_add, mul_one, add_sub_right_comm]
    exact ih.add ((pos_plus _ _).mul (pos_pow _))

private def up (a l : ℕ) : R := (1+q^(a+l))*plus a l - q*(plus a l-1)

private theorem up_step (a l : ℕ) :
    up a (l+1) = up a l + q^(2*(a+l)+1)*plus a l := by
  simp only [up, plus_tail]
  ring

private theorem up_pos (a l : ℕ) : Pos (up a l) := by
  induction l with
  | zero => simpa [up, plus] using pos_one.add (pos_pow a)
  | succ l ih =>
    rw [up_step]
    exact ih.add ((pos_pow _).mul (pos_plus _ _))

private theorem up_bound (a l i : ℕ) (hi : i < l) :
    Pos (up a l - q^(2*(a+i)+1)) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [up_step]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [add_sub_right_comm]
      exact (ih h).add ((pos_pow _).mul (pos_plus _ _))
    · rw [add_sub_assoc, ← mul_sub_one]
      exact (up_pos _ _).add ((pos_pow _).mul (plus_sub_one _ _))

private theorem endpoint {n : ℕ} (hn : 3 ≤ n) :
    (1+q^n)*plus n n - q*(plus n n-1) + q^(3*n)*plus (n+1) (n-2) =
      up n (n-1) + q^n*plus (n+1) (n-2) + q^(3*n-1)*plus n (n-1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [show m+2-1=m+1 by omega, show m+2-2=m by omega, show 3*(m+2)-1=3*m+5 by omega,
    up, plus_tail (m+2) (m+1), plus_head (m+2) m]
  ring

theorem strict_bound {n j : ℕ} (hn : 3 ≤ n) (hj : n < j) (hj' : j < 2*n) :
    Pos ((1+q^n)*plus n n - q*(plus n n-1) + q^(3*n)*plus (n+1) (n-2) - q^(2*j-1)) := by
  rw [endpoint hn, add_sub_right_comm, add_sub_right_comm,
    show 2*j-1=2*(n+(j-n-1))+1 by omega]
  exact ((up_bound _ _ _ (by omega)).add ((pos_pow _).mul (pos_plus _ _))).add
    ((pos_pow _).mul (pos_plus _ _))

theorem shift_right (a l : ℕ) :
    Pos ((1+q^(a+l))*plus a l - q*(plus a l-1)) := up_pos a l

theorem shift_left (a l : ℕ) :
    Pos (q*(1+q^a)*plus (a+1) l - (plus (a+1) l-1)) := by
  induction l generalizing a with
  | zero => simpa [plus] using pos_q.mul (pos_one.add (pos_pow a))
  | succ l ih =>
    rw [plus_head]
    convert (ih (a+1)).add ((pos_pow (2*a+2)).mul (pos_plus (a+1+1) l)) using 1
    ring

end DK
end
