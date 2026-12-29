import VEdge

/-! Local upper bounds for edge weights and move probabilities. -/
namespace QueensV
open QueensGeometry QueensGreedy QueensChain QueensOrient QueensSwitch
open QueensGrowth (width steps)
variable {k i M E H : Nat} {f : Density k} {c : Int} {p : List Cell} {v : V} {e : Cell}

theorem residual_floor (b : Balanced f c H) (lt : i < k) (d : Int) :
    k*f.D ≤ residual f c i d * (H+1) := by
  have le : i*load f c d*(H+1) ≤ k*f.D*H := by
    calc
      _ = i*((H+1)*load f c d) := by ac_rfl
      _ ≤ k*(H*f.D) := Nat.mul_le_mul (Nat.le_of_lt lt) (b.slack d)
      _ = _ := by ac_rfl
  rw [residual_exact _ _ b.strict lt,Nat.sub_mul,Nat.mul_succ (k*f.D)]
  omega

theorem weight_max (b : Balanced f c H) (h : Clear f c M) (hi : i ≤ steps k)
    (lt : i < k) (he : e ∈ edges k) :
    k*f.D * t f c M i e * (k-i)^2 ≤ fieldSize H*k*M := by
  have kd := Nat.mul_pos (show 0<k by omega) f.pos
  have le : (k*f.D)^2 ≤ den f c i e * (H+1)^2 := by
    rw [den,Nat.pow_two,Nat.pow_two,Nat.mul_mul_mul_comm (residual f c i (first e))]
    exact Nat.mul_le_mul (residual_floor b lt _) (residual_floor b lt _)
  apply Nat.le_of_mul_le_mul_right _ kd
  calc
    _ = t f c M i e * (k-i)^2 * (k*f.D)^2 := by rw [Nat.pow_two (k*f.D)]; ac_rfl
    _ ≤ t f c M i e * (k-i)^2 * (den f c i e * (H+1)^2) :=
      Nat.mul_le_mul_left _ le
    _ = ((k-i)^2 * den f c i e * t f c M i e) * (H+1)^2 := by ac_rfl
    _ = (k*f.w e)*(k^2*M*(H+1)^2) := by rw [t_den h hi he,Nat.pow_succ k 2]; ac_rfl
    _ ≤ (H*f.D)*(k^2*M*(H+1)^2) := Nat.mul_le_mul_right _ (b.upper e he)
    _ = _ := by rw [fieldSize,Nat.pow_two k]; ac_rfl

theorem mild {k : Nat} (tol : 8*width k^16*E ≤ M) : 2*E ≤ M := by
  have h : 2 ≤ 8*width k^16 :=
    Nat.le_trans (by decide : 2 ≤ 8) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold width; omega)))
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) tol

theorem move_max (b : Balanced f c H) (h : Clear f c M) (hi : p.length < steps k)
    (tol : 8*width k^16*E ≤ M)
    (est : VertexEstimate f c p M (A f c M p.length*f.D) E) (he : e ∈ moves k c p) :
    score f c p.length e * (k-p.length)^2 ≤ 2*fieldSize H*Z f c p := by
  have lt := Nat.lt_of_lt_of_le hi (Nat.sub_le k _)
  let a := A f c M p.length*f.D
  have low : M ≤ 2*(a*Z f c p) := by
    have := mild tol
    have t : M ≤ a * Z f c p + E := est.low
    omega
  have pos := Nat.pos_of_mul_pos_right (show 0 < a * Z f c p by have := h.pos; omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0<k) pos)
  calc
    _ = k*f.D * t f c M p.length e * (k-p.length)^2 := by unfold t a; ac_rfl
    _ ≤ fieldSize H*k*M := weight_max b h (Nat.le_of_lt hi) lt (moves_edge he)
    _ ≤ fieldSize H*k*(2*(a*Z f c p)) := Nat.mul_le_mul_left _ low
    _ = _ := by ac_rfl

theorem weight_vertex (b : Balanced f c H) (h : Clear f c M) (hi : i ≤ steps k)
    (lt : i < k) (he : e ∈ edges k) (v : V) :
    r f c i v * t f c M i e * (k-i)^2 ≤ fieldSize H*k*M :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    (weight_max b h hi lt he)

#print axioms move_max
end QueensV
