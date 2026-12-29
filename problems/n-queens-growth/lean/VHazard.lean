import VWeights

namespace QueensV
open QueensGreedy QueensGeometry QueensChain QueensSwitch
open QueensGrowth (steps width)

private theorem raw_hit {D l r h M E a Z R : Nat}
    (hm : 0 < M) (small : 2*E ≤ M) (low : M ≤ a*Z+E) (up : a*Z ≤ M+E)
    (hl : l ≤ D) (hr : R*D ≤ r) (pos : 0 < r)
    (input : Close (h*r*a) (M*l) (E*D)) :
    Close (h*r*M*R) (Z*l*M*R) (4*E*Z*r) ∧ h*R ≤ 3*Z := by
  have hp := Nat.pos_of_mul_pos_right (show 0 < a*Z by omega)
  have x := Nat.mul_le_mul_right l low
  have y := Nat.mul_le_mul_right l up
  rw [Nat.add_mul, Nat.mul_right_comm a Z, Nat.mul_comm a l, Nat.mul_assoc] at x y
  have xl := Nat.mul_le_mul_left E hl
  have near : Close (h*r*a) (Z*l*a) (2*E*D) := by
    rw [Nat.mul_assoc 2]
    have e : Z*l*a = l*(a*Z) := by ac_rfl
    rw [e]
    unfold Close at *
    constructor <;> omega
  have err : 2*E*D * (M*R) ≤ 4*E*Z*r*a := by
    calc
      _ = 2*E*(R*D)*M := by ac_rfl
      _ ≤ 2*E*r*(2*(a*Z)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (by omega)
      _ = _ := by rw [show (4:Nat) = 2*2 by decide]; ac_rfl
  have trans (u v : Nat) (g : u*a ≤ v*a+2*E*D) :
      u*M*R ≤ v*M*R + 4*E*Z*r := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.add_mul]
    calc
      _ = u*a*(M*R) := by ac_rfl
      _ ≤ (v*a+2*E*D)*(M*R) := Nat.mul_le_mul_right _ g
      _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) err
  have estimate := trans _ _ near.1
  refine ⟨⟨estimate,trans _ _ near.2⟩,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos hm)
  calc
    _ = h*r*M*R := by ac_rfl
    _ ≤ Z*l*M*R+4*E*Z*r := estimate
    _ = Z*M*(R*l)+Z*r*(4*E) := by ac_rfl
    _ ≤ Z*M*r+Z*r*(2*M) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ hl) hr))
      (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [show (3:Nat)=1+2 by decide,Nat.add_mul,Nat.add_mul,Nat.one_mul]; ac_rfl

variable {k M E : Nat} {f : Density k} {c : Int} {p : List Cell} {v : V}

theorem hazard_local (hs : Strict f c) (hm : 0 < M) (hi : p.length < steps k)
    (tol : 8*width k^16*E ≤ M)
    (est : VertexEstimate f c p M (A f c M p.length*f.D) E)
    (input : Close (X f c M p v * f.D) (M*level f c v) (E*f.D)) :
    let h := hits c (moves k c p) (score f c p.length) v
    Close (h*r f c p.length v*M*(k-p.length))
      (Z f c p * level f c v * M * (k-p.length)) (4*E*Z f c p*r f c p.length v) ∧
      h*(k-p.length) ≤ 3*Z f c p := by
  apply raw_hit hm (mild tol) est.low est.high (level_le hs v) (r_min hs v)
    (r_pos hs (Nat.lt_of_lt_of_le hi (Nat.sub_le k _)) v)
  rw [X_hits] at input
  rw [show hits c (moves k c p) (score f c p.length) v * r f c p.length v *
      (A f c M p.length * f.D) =
      r f c p.length v * A f c M p.length * hits c (moves k c p) (score f c p.length) v * f.D
      by ac_rfl]
  exact input

end QueensV
