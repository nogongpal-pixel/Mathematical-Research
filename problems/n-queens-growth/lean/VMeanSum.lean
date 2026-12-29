import VMean

/-! Weighted averaging of the per-edge errors. The two finite sums
are interchanged before clearing the common positive scale M. -/
namespace QueensV
open QueensGeometry QueensChain

theorem mean_sum {S : List Cell} {q a b : Cell → Nat} {v : V} {c : Int}
    {R M L Z E : Nat} (mp : 0 < M) (sum : total S a ≤ 2*M)
    (per : ∀ e ∈ S, Close (total S (fun x => q x * response c v e (a e) (b e) x) * R^2 * M)
      (Z * a e * R^2 * M) (a e*Z*(12*E*R+226*L*M))) :
    Close (total S (fun x => q x * total S (fun e => response c v e (a e) (b e) x)) * R^2)
      (Z * total S a * R^2) (Z*(24*E*R+452*L*M)) := by
  let B := 12*E*R + 226*L*M
  let err := fun e => a e * Z * B
  let old := fun e => Z * a e * R^2 * M
  let new := fun e => total S (fun x => q x * response c v e (a e) (b e) x) * R^2 * M
  have direct : total S new ≤ total S old + total S err := by
    rw [← total_add]
    exact total_le fun e he => (per e he).1
  have reverse : total S old ≤ total S new + total S err := by
    rw [← total_add]
    exact total_le fun e he => (per e he).2
  have x : total S old = Z * total S a * R^2 * M := by
    unfold old
    rw [total_mul,total_mul,Nat.mul_comm Z (total _ _),← total_mul S a Z]
    refine congrArg (fun n => n * R^2 * M) ?_
    exact congrArg List.sum (List.map_congr_left fun _ _ => Nat.mul_comm _ _)
  have y : total S new =
      total S (fun x => q x * total S (fun e => response c v e (a e) (b e) x)) * R^2 * M := by
    unfold new
    rw [total_mul,total_mul,interchange]
    refine congrArg (fun n => n * R^2 * M) (congrArg List.sum (List.map_congr_left ?_))
    intro x _
    rw [Nat.mul_comm (q x),← total_mul]
    exact congrArg List.sum (List.map_congr_left fun _ _ => Nat.mul_comm _ _)
  have z : total S err ≤ Z * (24*E*R+452*L*M) * M := by
    unfold err
    rw [total_mul,total_mul]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sum)) ?_
    unfold B
    rw [show (24:Nat) = 2*12 by rfl, show (452:Nat) = 2*226 by rfl]
    exact Nat.le_of_eq (by simp only [Nat.mul_add,Nat.add_mul]; ac_rfl)
  rw [x,y] at direct reverse
  constructor <;> apply Nat.le_of_mul_le_mul_right _ mp <;> rw [Nat.add_mul] <;> omega

#print axioms mean_sum
end QueensV
