import VBase

/-!
# Expected contribution of one observed edge

A hit on the observed vertex freezes its old value. A disjoint move
increases the value to Y, and a clash elsewhere removes the term.
The second-order errors are 22 for the inverse product, 36L for the
pairwise intersections and 168 for suppressing growth on clashes.
-/

namespace QueensV
open QueensGeometry QueensOrient QueensChain

def response (c : Int) (v : V) (e : Cell) (X Y : Nat) (x : Cell) :=
  if v ∈ verts c x then X else if Apart c x e then Y else 0

variable {S : List Cell} {q : Cell → Nat} {c : Int} {v : V} {e : Cell}
    {R M L Z X Y E : Nat}

theorem response_partition (mass : total S q = Z)
    (freeze : ∀ x ∈ S, v ∈ verts c x → ¬ Apart c x e) (inc : X ≤ Y) :
    total S (fun x => q x * response c v e X Y x) +
      losses c S q e v * X + clashes c S q e * (Y-X) = Z * Y := by
  rw [← mass,losses,clashes,← total_mul,← total_mul,← total_mul,← total_add,← total_add]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x hx
  by_cases hit : v ∈ verts c x
  · simp [response,hit,freeze x hx hit,← Nat.mul_add,Nat.add_sub_of_le inc]
  by_cases ok : Apart c x e <;>
    simp [response,hit,ok,← Nat.mul_add,Nat.add_sub_of_le inc]

private theorem mean_budget (lh : 0 < L) (mp : 0 < M) :
    X*Z*(12*E*R+22*M) + X*Z*(36*L*M) + X*Z*(168*M) ≤
      X*Z*(12*E*R+226*L*M) := by
  have lm : M ≤ L*M := by
    by_cases eq : L = 1
    · simp [eq]
    have lt := Nat.mul_lt_mul_of_pos_right (show 1 < L by omega) mp
    omega
  rw [← Nat.mul_add,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_assoc 36,Nat.mul_assoc 226]
  omega

private theorem mean_algebra {F b z H : Nat} (lh : 0 < L) (mp : 0 < M)
    (inc : X ≤ Y) (step : (Y-X)*R ≤ 14*X)
    (close : Close ((Y-X)*Z*M*R^2) (X*H*M*R^2) (X*Z*(12*E*R+22*M)))
    (zs : z*R ≤ 12*Z) (one : b ≤ H) (two : H*R^2 ≤ b*R^2+36*L*Z)
    (part : F + b*X + z*(Y-X) = Z*Y) :
    Close (F*R^2*M) (Z*X*R^2*M) (X*Z*(12*E*R+226*L*M)) := by
  have diff : F*R^2*M + X*b*M*R^2 + (Y-X)*z*M*R^2 =
      Z*X*R^2*M + (Y-X)*Z*M*R^2 := by
    calc
      _ = (F + b*X + z*(Y-X))*(R^2*M) := by simp only [Nat.add_mul]; ac_rfl
      _ = Z*(X+(Y-X))*(R^2*M) := by rw [part,Nat.add_sub_of_le inc]
      _ = _ := by rw [Nat.mul_add,Nat.add_mul]; ac_rfl
  have loss : X*b*M*R^2 ≤ X*H*M*R^2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ one))
  have overlap : X*H*M*R^2 ≤ X*b*M*R^2 + X*Z*(36*L*M) := by
    calc
      _ = (X*M)*(H*R^2) := by ac_rfl
      _ ≤ (X*M)*(b*R^2+36*L*Z) := Nat.mul_le_mul_left _ two
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  have damp : (Y-X)*z*M*R^2 ≤ X*Z*(168*M) := by
    calc
      _ = ((Y-X)*R)*(z*R)*M := by rw [Nat.pow_two]; ac_rfl
      _ ≤ (14*X)*(12*Z)*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul step zs)
      _ = _ := by rw [show (168:Nat)=14*12 by rfl]; ac_rfl
  have allow := mean_budget (X:=X) (Z:=Z) (E:=E) (R:=R) lh mp
  unfold Close at *
  omega

theorem mean_error (mass : total S q = Z)
    (freeze : ∀ x ∈ S, v ∈ verts c x → ¬ Apart c x e)
    (lh : 0 < L) (mp : 0 < M) (inc : X ≤ Y) (step : (Y-X)*R ≤ 14*X)
    (close : Close ((Y-X)*Z*M*R^2) (X*total ((verts c e).erase v) (hits c S q)*M*R^2)
      (X*Z*(12*E*R+22*M)))
    (zs : clashes c S q e * R ≤ 12*Z)
    (b : losses c S q e v ≤ total ((verts c e).erase v) (hits c S q))
    (b2 : total ((verts c e).erase v) (hits c S q)*R^2 ≤
      losses c S q e v*R^2+36*L*Z) :
    Close (total S (fun x => q x * response c v e X Y x) * R^2 * M)
      (Z * X * R^2 * M) (X*Z*(12*E*R+226*L*M)) :=
  mean_algebra lh mp inc step close zs b b2 (response_partition mass freeze inc)

#print axioms mean_error
end QueensV
