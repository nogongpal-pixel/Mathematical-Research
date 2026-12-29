import VBase
import ThreeLinear

/-! The three vertices other than the tracked vertex control the
multiplicative change of a surviving term. Interpret all rational
quantities by cross multiplication against the product of residuals. -/

namespace QueensV
open QueensChain QueensFactors

private theorem transport {a b d x y z : Nat} (h : Close a b d)
    (left : a = x) (right : b = y) (err : d = z) : Close x y z := by
  rw [← left,← right,← err]
  exact h

private theorem scale_close {a b d : Nat} (h : Close a b d) (m : Nat) :
    Close (a*m) (b*m) (d*m) := by
  have l := Nat.mul_le_mul_right m h.1
  have r := Nat.mul_le_mul_right m h.2
  rw [Nat.add_mul] at l r
  exact ⟨l,r⟩

private theorem add_close {a b d x y z : Nat} (h : Close a b d) (g : Close x y z) :
    Close (a+x) (b+y) (d+z) := by
  unfold Close at *
  omega

private theorem join_close {a b c d e : Nat} (h : Close a b d) (g : Close c b e) :
    Close a c (e+d) := by
  unfold Close at *
  omega

private theorem hazards {U : List V} {r l h : V → Nat} {R M Z E : Nat}
    (haz : ∀ u ∈ U, Close (h u*r u*M*R) (Z*l u*M*R) (4*E*Z*r u)) :
    Close (total U h * mult U r * M * R) (Z * linear r l U * M * R)
      (U.length * (4*E*Z*mult U r)) := by
  induction U with
  | nil => simp [Close,linear]
  | cons u us ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp haz
    have both := add_close (scale_close one (mult us r)) (scale_close (ih rest) (r u))
    rw [total_cons,mult_cons,linear,List.length_cons,Nat.succ_mul]
    refine transport both ?_ ?_ ?_
    · simp only [Nat.add_mul]; ac_rfl
    · simp only [Nat.add_mul,Nat.mul_add]; ac_rfl
    · rw [Nat.mul_assoc (4*E*Z) (r u),Nat.add_comm]
      exact congrArg (· + 4*E*Z*(r u*mult us r)) (by ac_rfl)

theorem term_ratio {U : List V} {r l h : V → Nat} {R M Z X Y E : Nat}
    (len : U.length=3) (hr : ∀ u ∈ U, 0 < r u) (step : ∀ u ∈ U, R*l u ≤ r u)
    (big : 2 ≤ R) (eq : Y*mult U (fun u => r u-l u) = X*mult U r)
    (haz : ∀ u ∈ U, Close (h u*r u*M*R) (Z*l u*M*R) (4*E*Z*r u)) :
    X ≤ Y ∧ (Y-X)*R ≤ 14*X ∧
    Close ((Y-X)*Z*M*R^2) (X*total U h*M*R^2) (X*Z*(12*E*R+22*M)) := by
  obtain ⟨ls,T,expand,ts⟩ := product_expansion big step
  rw [len] at ls ts
  obtain ⟨order,small,low,high⟩ :=
    relative (residual_positive big hr step) (residual_le U r l) big eq expand ls ts
  refine ⟨order,small,?_⟩
  let A := mult U r
  let S := linear r l U
  have gap : Close ((Y-X)*A*R^2) (X*S*R^2) (22*X*A) :=
    ⟨high,Nat.le_trans low (Nat.le_add_right _ _)⟩
  have hz := hazards haz
  rw [len] at hz
  have norm : Close ((X*total U h*M*R^2)*A) (X*S*R^2*(Z*M)) (X*Z*(12*E*R)*A) := by
    refine transport (scale_close hz (X*R)) ?_ ?_ ?_ <;>
      simp only [A,S,Nat.pow_two,show (12:Nat) = 3*4 by rfl] <;> ac_rfl
  have result : Close ((Y-X)*Z*M*R^2*A) (X*total U h*M*R^2*A)
      (X*Z*(12*E*R+22*M)*A) := by
    refine transport (join_close (scale_close gap (Z*M)) norm) ?_ rfl ?_
    · ac_rfl
    rw [Nat.mul_add,Nat.add_mul]
    ac_rfl
  have ap : 0 < A := mult_pos hr
  constructor
  · apply Nat.le_of_mul_le_mul_right _ ap
    rw [Nat.add_mul]
    exact result.1
  apply Nat.le_of_mul_le_mul_right _ ap
  rw [Nat.add_mul]
  exact result.2

#print axioms term_ratio
end QueensV
