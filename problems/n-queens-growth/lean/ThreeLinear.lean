import ThreeFactors

/-! General finite-difference conversion: if Y B = X A, then the
nonlinear part of (Y−X)A − XS is exactly XT/B. -/
namespace QueensFactors

variable {A B S T X Y R : Nat}

private theorem residual_identity (eq : Y*B = X*A) (order : X ≤ Y)
    (expansion : A*A = B*(A+S) + T) :
    B*((Y-X)*A) = B*(X*S) + X*T := by
  apply Nat.add_left_cancel (n := B*(X*A))
  calc
    _ = B*((X+(Y-X))*A) := by rw [Nat.add_mul,Nat.mul_add B]
    _ = Y*B*A := by rw [Nat.add_sub_of_le order]; ac_rfl
    _ = X * (B*(A+S)+T) := by rw [eq,← expansion,Nat.mul_assoc]
    _ = _ := by simp only [Nat.mul_add]; ac_rfl

theorem relative (bp : 0 < B) (ba : B ≤ A) (two : 2 ≤ R)
    (eq : Y*B = X*A) (expansion : A*A = B*(A+S) + T)
    (ls : S*R ≤ 3*A) (ts : T*R^2 ≤ 22*A*B) :
    X ≤ Y ∧ (Y-X)*R ≤ 14*X ∧
    X*S*R^2 ≤ (Y-X)*A*R^2 ∧ (Y-X)*A*R^2 ≤ X*S*R^2 + 22*X*A := by
  have order : X ≤ Y := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left X ba) (Nat.le_of_eq eq.symm)) bp
  have v := residual_identity eq order expansion
  have lower : X*S ≤ (Y-X)*A := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [v]
    exact Nat.le_add_right _ _
  have upper : (Y-X)*A*R^2 ≤ X*S*R^2 + 22*X*A := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [← Nat.mul_assoc B,v,Nat.add_mul,Nat.mul_add B,Nat.mul_assoc B (X*S)]
    apply Nat.add_le_add_left
    rw [Nat.mul_assoc X]
    exact Nat.le_trans (Nat.mul_le_mul_left X ts) (Nat.le_of_eq (by ac_rfl))
  refine ⟨order,?_,Nat.mul_le_mul_right _ lower,upper⟩
  apply Nat.le_of_mul_le_mul_right (c := A*R) _
    (Nat.mul_pos (Nat.lt_of_lt_of_le bp ba) (by omega))
  calc
    _ = (Y-X)*A*R^2 := by rw [Nat.pow_two]; ac_rfl
    _ ≤ _ := upper
    _ = X*(S*R)*R + 22*(X*A) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ X*(3*A)*R + (11*R)*(X*A) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ls))
        (Nat.mul_le_mul_right _ (by omega))
    _ = 3*(X*A*R) + 11*(X*A*R) := by ac_rfl
    _ = _ := by rw [← Nat.add_mul,show (3:Nat)+11=14 by rfl]; ac_rfl

#print axioms relative
end QueensFactors
