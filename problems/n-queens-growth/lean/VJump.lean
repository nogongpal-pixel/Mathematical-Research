import VJoint

/-!
# Summing a single update at a vertex

When the sampled edge covers the vertex, its signal is frozen. Otherwise
at most twelve of its occupied terms disappear. Surviving terms increase
by at most 14/R of their old weight. All calculations use integer weights
and remain valid at zero scale.
-/
namespace QueensV
open QueensGeometry QueensOrient QueensChain

theorem jump_bound {k R L M : Nat} {c : Int} {S : List Cell} {v : V} {x : Cell}
    {a b : Cell → Nat} (hc : c=0 ∨ c=1) (nd : S.Nodup) (legal : ∀ e ∈ S, e ∈ edges k)
    (hx : x ∈ S) (sum : total S a ≤ 2*M) (small : ∀ e ∈ S, a e * R^2 ≤ L*k*M)
    (inc : ∀ e ∈ S, a e ≤ b e) (step : ∀ e ∈ S, (b e-a e)*R ≤ 14*a e)
    (zero : ∀ e ∈ S, v ∉ verts c e → a e=0 ∧ b e=0) :
    Close (total S (fun e => if v ∈ verts c x then a e else if Apart c x e then b e else 0)*R^2)
      (total S a*R^2) ((12*L*k+28*R)*M) := by
  by_cases hit : v ∈ verts c x
  · simp only [hit,if_true,Close]
    constructor <;> exact Nat.le_add_right _ _
  simp only [if_neg hit]
  let new := fun e => if Apart c x e then b e else 0
  let blocked := fun e => decide (v ∈ verts c e ∧ ¬Apart c x e)
  have up : total S new * R ≤ total S a * R + total S a * 14 := by
    rw [← total_mul, ← total_mul, ← total_mul, ← total_add]
    apply total_le
    intro e he
    have h := step e he
    rw [Nat.sub_mul,Nat.mul_comm 14] at h
    unfold new
    split <;> omega
  have down : total S a ≤ total S new + total (S.filter blocked) a := by
    rw [QueensPadding.total_filter,← total_add]
    apply total_le
    intro e he
    by_cases ap : Apart c x e
    · simp [new,blocked,ap,inc e he]
    by_cases ev : v ∈ verts c e
    · simp [new,blocked,ap,ev]
    exact Nat.le_trans (Nat.le_of_eq (zero e he ev).1) (Nat.zero_le _)
  have few : (S.filter blocked).length ≤ 12 := blocked_count hc nd legal (legal x hx) hit
  have loss : total (S.filter blocked) a * R^2 ≤ 12*L*k*M := by
    rw [← total_mul]
    calc
      _ ≤ total (S.filter blocked) (fun _ => L*k*M) :=
        total_le fun e he => small e (List.mem_filter.mp he).1
      _ = (S.filter blocked).length * (L*k*M) := total_const _ _
      _ ≤ 12 * (L*k*M) := Nat.mul_le_mul_right _ few
      _ = _ := by ac_rfl
  constructor
  · calc
      total S new * R^2 = total S new * R * R := by rw [Nat.pow_two,Nat.mul_assoc]
      _ ≤ (total S a * R + total S a * 14) * R := Nat.mul_le_mul_right _ up
      _ = total S a * R^2 + total S a * 14 * R := by
        rw [Nat.add_mul,Nat.pow_two,Nat.mul_assoc (total S a) R]
      _ ≤ total S a * R^2 + (2*M) * 14 * R :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sum)) _
      _ ≤ total S a * R^2 + (12*L*k+28*R)*M := by
        rw [Nat.add_mul,show 2*M*14*R = 28*R*M by rw [show 28=2*14 by rfl]; ac_rfl]
        omega
  · calc
      _ ≤ (total S new + total (S.filter blocked) a)*R^2 := Nat.mul_le_mul_right _ down
      _ ≤ total S new * R^2 + (12*L*k+28*R)*M := by
        rw [Nat.add_mul,Nat.add_mul]
        omega

#print axioms jump_bound
end QueensV
