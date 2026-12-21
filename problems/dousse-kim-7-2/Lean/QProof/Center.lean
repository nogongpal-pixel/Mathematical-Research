import QProof.CenterBase
import Mathlib.Data.Nat.Find
namespace DK72

/-- Once the first differences become nonpositive in the central interval,
    the curvature inequality forces them to stay so until the right wing. -/
theorem unimodal_of_central {m n : Nat} (w : Wings m n) (c : Central m n) :
    Unimodal (F m n) := by
  have ex : ∃ j, m*n ≤ 2*j+1 ∧ F m n (j+1) ≤ F m n j :=
    ⟨m*n + m, by omega, w.2 _ (by omega)⟩
  refine ⟨Nat.find ex, ?_, ?_⟩ <;> intro j hj
  · have no := Nat.find_min ex hj
    have left := w.1 j
    omega
  · induction j, hj using Nat.le_induction with
    | base => exact (Nat.find_spec ex).2
    | succ k hk ih =>
      have e := (Nat.find_spec ex).1
      have mid := c (k+1) (by omega)
      have right := w.2 (k+1)
      simp only [Nat.add_sub_cancel] at mid
      omega
end DK72
