import VertexArithmetic

/-! Weighted union bound with a common additive error ε/M at each
vertex. The 6/a² term accounts for all second-order errors. -/
namespace QueensGreedy

def HitBound (M ε Z hit X Y : Nat) : Prop :=
  hit * X * M ≤ Z * (Y*M + X*ε)

def FourHits (M ε Z a b c u v h₁ h₂ h₃ h₄ : Nat) : Prop :=
  HitBound M ε Z h₁ a 1 ∧ HitBound M ε Z h₂ a 1 ∧
  HitBound M ε Z h₃ b u ∧ HitBound M ε Z h₄ c v

variable {M ε δ Z a b c u v h₁ h₂ h₃ h₄ safe : Nat}

private theorem hit_scale {h X Y R d : Nat} (bound : HitBound M ε Z h X Y) (eq : X*d = R) :
    h*(R*M) ≤ Z*((d*Y)*M + R*ε) := by
  unfold HitBound at bound
  rw [← eq]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_right d bound)
    (Nat.le_of_eq ?_))
  · ac_rfl
  · rw [Nat.mul_assoc Z, Nat.add_mul]
    ac_rfl

private theorem hit_add {R h g x y : Nat} (hx : h*R ≤ Z*x) (hy : g*R ≤ Z*y) :
    (h+g)*R ≤ Z*(x+y) := by
  rw [Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add hx hy

private theorem four_sum (hits : FourHits M ε Z a b c u v h₁ h₂ h₃ h₄) :
    let R := a^2 * (b*c)
    (h₁+h₂+h₃+h₄)*(R*M) ≤ Z*(linear a b c u v*M + 4*R*ε) := by
  let R := a^2 * (b*c)
  have x : a*(a*(b*c)) = R := by unfold R; rw [Nat.pow_two,Nat.mul_assoc]
  have y : b*(a^2*c) = R := by unfold R; ac_rfl
  have z : c*(a^2*b) = R := by unfold R; ac_rfl
  have h := hit_add (hit_add (hit_add (hit_scale hits.1 x) (hit_scale hits.2.1 x))
    (hit_scale hits.2.2.1 y)) (hit_scale hits.2.2.2 z)
  refine Nat.le_trans h (Nat.le_of_eq (congrArg (Z * ·) ?_))
  simp only [linear,Nat.add_mul,Nat.mul_one]
  change _ = _ + 4*R*ε
  rw [Nat.mul_assoc 4 R ε]
  omega

private theorem cross_budget {P Q L D : Nat} (approx : Q + L ≤ P + 6*D)
    (err : 6*M*D + 4*P*ε ≤ P*δ) :
    (L*M + 4*P*ε) + Q*M ≤ P*M + P*δ := by
  have h := Nat.mul_le_mul_right M approx
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm 6] at h
  omega

private theorem compensating {P Q L hits : Nat}
    (cover : Z ≤ safe + hits)
    (weight : hits*(P*M) ≤ Z*L)
    (adjust : L + Q*M ≤ P*M + P*δ) :
    Z*(Q*M) ≤ safe*(P*M) + Z*(P*δ) := by
  have x := Nat.mul_le_mul_right (P*M) cover
  have y := Nat.mul_le_mul_left Z adjust
  rw [Nat.add_mul] at x
  rw [Nat.mul_add,Nat.mul_add] at y
  omega

theorem four_control (ha : 0 < a) (hu : a*u ≤ b) (hv : a*v ≤ c)
    (cover : Z ≤ safe + (h₁+h₂+h₃+h₄))
    (hits : FourHits M ε Z a b c u v h₁ h₂ h₃ h₄)
    (err : 6*M + 4*ε*a^2 ≤ δ*a^2) :
    Z*((a-1)^2*((b-u)*(c-v))*M) ≤ safe*(a^2*(b*c)*M) + Z*(a^2*(b*c)*δ) := by
  refine compensating cover (four_sum hits)
    (cross_budget (four_decrements ha hu hv) ?_)
  have h := Nat.mul_le_mul_right (b*c) err
  rw [Nat.add_mul] at h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : 6*M*(b*c) + 4*(a^2*(b*c))*ε =
    6*M*(b*c) + 4*ε*a^2*(b*c))) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

end QueensGreedy
