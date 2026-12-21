import QProof.CenterBase
namespace DK72

def f1 (n d : Nat) := if d = 0 then 1 else if d ≤ n then 2 else 0

def f2 (n d : Nat) :=
  if d = 0 then 1 else if d ≤ n then 2*d else 2*(2*n+1-d)

def flag (p : Prop) [Decidable p] : Int := if p then 1 else 0

/-- Closed form for the first difference at width three. -/
def diff3 (n d : Nat) : Int :=
  -flag (d = 0) + 2*flag (d+1 ≤ n) - 2*flag (1 ≤ d ∧ d ≤ n)
    + 4*(min n d : Nat) - 2*(min (4*n) (2*d-1) : Nat) + 2*(min (2*n) ((2*d-1)/3) : Nat)

def inc (n d : Nat) :=
  if n+1 ≤ d then f2 (n+1) (d-(n+1)) + f2 n (d-(n+1)) else 0

set_option maxHeartbeats 4000000 in
theorem diff3_inc (n d : Nat) :
    diff3 (n+1) d = diff3 n d + inc n (d+1) - inc n d := by
  unfold diff3 flag inc f2
  grind (splits := 45)


theorem sign3 (n d : Nat) :
    (d < (3*n+1)/2 → 0 ≤ diff3 n d) ∧ ((3*n+1)/2 ≤ d → diff3 n d ≤ 0) := by
  unfold diff3 flag
  split <;> split <;> split <;> omega


theorem F_one (n d : Nat) : F 1 n d = f1 n d := by
  induction n <;> simp [F, f1, *] <;> (repeat' split) <;> omega

theorem F_two (n d : Nat) : F 2 n d = f2 n d := by
  induction n <;> simp [F_one, F, f1, f2, *] <;> (repeat' split) <;> omega

theorem F_three (n d : Nat) : (F 3 n (d+1) : Int) - F 3 n d = diff3 n d := by
  induction n <;> simp only [F, F_two, diff3_inc, inc]
  · simp [diff3, flag]
    (repeat' split) <;> omega
  · simp only [Nat.reduceAdd]
    omega

theorem unimodal_zero (n : Nat) : Unimodal (F 0 n) := by
  refine ⟨0, ?_, ?_⟩ <;> intro j hj <;> simp [F] <;> omega

theorem unimodal_one (n : Nat) : Unimodal (F 1 n) := by
  refine ⟨n, ?_, ?_⟩ <;> intro j hj <;> simp only [F_one, f1] <;> grind

theorem unimodal_two (n : Nat) : Unimodal (F 2 n) := by
  refine ⟨n, ?_, ?_⟩ <;> intro j hj <;> simp only [F_two, f2] <;> grind

theorem unimodal_three (n : Nat) : Unimodal (F 3 n) := by
  refine ⟨(3*n+1)/2, ?_, ?_⟩ <;> intro j hj <;> (have eq := F_three n j) <;> (have sign := sign3 n j) <;> omega

/-- No additional mathematical hypotheses. -/
theorem short_side (m n : Nat) (hm : m ≤ 3) : Unimodal (F m n) := by
  have disj : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases disj with rfl | rfl | rfl | rfl
  · exact unimodal_zero n
  · exact unimodal_one n
  · exact unimodal_two n
  · exact unimodal_three n

end DK72
