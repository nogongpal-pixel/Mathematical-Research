import Sums

/-!
# The second-order error for a product of inverse residual factors

Let A and B be the products of the old and new residuals. Write
S = A ∑(l/r), using an integral recursion instead of division.
The gap in A² = B(A+S) + T is nonnegative. On adjoining a factor
(r,l), the exact recurrence is T' = r² T + l B S'.
The bound T R² ≤ cₙ AB has constants 0, 2, 8, 22 for n = 0, 1, 2, 3.
-/

namespace QueensFactors
open QueensChain
variable {α : Type} {U : List α} {r l : α → Nat} {R : Nat}

def linear (r l : α → Nat) : List α → Nat
  | [] => 0
  | u :: us => r u * linear r l us + l u * mult us r

def second : Nat → Nat
  | 0 => 0
  | n+1 => 2*(second n + (n+1))

private theorem expand {a b A B S T : Nat} (ab : b ≤ a)
    (eq : A*A = B*(A+S) + T) :
    (a*A)*(a*A) = (a-b)*B * (a*A + (a*S + b*A)) +
      ((a*a)*T + b*B*(a*S + b*A)) := by
  calc
    _ = (a*a)*(A*A) := by ac_rfl
    _ = (a*a)*(B*(A+S)+T) := by rw [eq]
    _ = (a-b)*B*(a*A) + (a*B)*(a*S+b*A) + (a*a)*T := by
      have same : a*a = (a-b)*a + b*a := by rw [← Nat.add_mul,Nat.sub_add_cancel ab]
      simp only [Nat.mul_add]
      rw [show a*a*(B*A) = ((a-b)*a+b*a)*(B*A) from congrArg (· * (B*A)) same,Nat.add_mul]
      ac_rfl
    _ = _ := by
      rw [show a*B = (a-b)*B+b*B by rw [← Nat.add_mul,Nat.sub_add_cancel ab],
        Nat.add_mul ( (a-b)*B) (b*B), Nat.mul_add ((a-b)*B) (a*A)]
      ac_rfl

private theorem linear_step {a b A S n : Nat} (ab : R*b ≤ a) (old : S*R ≤ n*A) :
    (a*S + b*A)*R ≤ (n+1)*(a*A) := by
  calc
    _ = a*(S*R) + (R*b)*A := by rw [Nat.add_mul]; ac_rfl
    _ ≤ a*(n*A) + a*A := Nat.add_le_add (Nat.mul_le_mul_left _ old) (Nat.mul_le_mul_right _ ab)
    _ = _ := by rw [Nat.succ_mul]; ac_rfl

private theorem second_step {a b A B S T n : Nat} (two : 2 ≤ R) (ab : R*b ≤ a)
    (old : T * R^2 ≤ second n * A * B) (ls : S*R ≤ (n+1)*(a*A)) :
    ((a*a)*T + b*B*S) * R^2 ≤ second (n+1) * (a*A) * ((a-b)*B) := by
  have bound : a ≤ 2*(a-b) := by
    have := Nat.le_trans (Nat.mul_le_mul_right b two) ab
    omega
  calc
    _ = (a*a)*(T*R^2) + B*((R*b)*(S*R)) := by rw [Nat.add_mul, Nat.pow_two]; ac_rfl
    _ ≤ (a*a)*(second n * A*B) + B*(a*((n+1)*(a*A))) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ old) (Nat.mul_le_mul_left _ (Nat.mul_le_mul ab ls))
    _ = ((second n + (n+1))*(a*A)*B) * a := by simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; ac_rfl
    _ ≤ ((second n + (n+1))*(a*A)*B) * (2*(a-b)) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [second]; ac_rfl

theorem product_expansion (two : 2 ≤ R) (small : ∀ u ∈ U, R*l u ≤ r u) :
    let A := mult U r
    let B := mult U (fun u => r u - l u)
    let S := linear r l U
    S*R ≤ U.length*A ∧
      ∃ T : Nat, A*A = B*(A+S) + T ∧ T*R^2 ≤ second U.length * A*B := by
  induction U with
  | nil => exact ⟨by simp [linear],0,by simp [linear],by simp⟩
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp small
    obtain ⟨ls,T,eq,ts⟩ := ih tail
    have fresh := linear_step head ls
    have ab : l u ≤ r u := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < R)) head
    exact ⟨fresh,_,expand ab eq,second_step two head ts fresh⟩

theorem residual_positive (two : 2 ≤ R) (pos : ∀ u ∈ U, 0 < r u)
    (small : ∀ u ∈ U, R*l u ≤ r u) :
    0 < mult U (fun u => r u-l u) := by
  apply mult_pos
  intro u hu
  have := Nat.le_trans (Nat.mul_le_mul_right (l u) two) (small u hu)
  have := pos u hu
  omega

theorem residual_le (U : List α) (r l : α → Nat) :
    mult U (fun u => r u - l u) ≤ mult U r := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons u us ih => exact Nat.mul_le_mul (Nat.sub_le _ _) ih

end QueensFactors
