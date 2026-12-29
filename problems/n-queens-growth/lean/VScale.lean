import VBase
import WidthPower

/-! Integer scales for the moving vertex weights and the jump budget.
The product extends through every reachable final length. No division
requires rounding a vertex weight. -/
namespace QueensV
open QueensGeometry QueensGreedy QueensChain
open QueensGrowth (steps width loss)

variable {k i H M : Nat} {c : Int} {f : Density k}

theorem last_step (size : width k ^ 2 ≤ k) : steps k < k := by
  have w : 0 < width k := by unfold width; omega
  have h : 1 ≤ loss k := (Nat.le_div_iff_mul_le (Nat.mul_pos w w)).mpr
    (by rw [Nat.one_mul,← Nat.pow_two]; exact size)
  have pk := Nat.lt_of_lt_of_le (Nat.pow_pos w) size
  unfold steps
  omega

theorem choose_scale (f : Density k) (c : Int) (size : width k ^ 2 ≤ k)
    (hH : 0 < H) :
    ∃ M B, Clear f c M ∧ 0 < B ∧ k*B = 64*fieldSize H*width k^4*M := by
  let gram := fun i => (k-i)^2 * common f c i
  let P := mult (List.range (steps k + 1)) gram
  let d := f.D*P
  let M := k*d
  have endLt := last_step size
  have pP : 0 < P := by
    apply mult_pos
    intro i hi
    have lt := List.mem_range.mp hi
    exact Nat.mul_pos (Nat.pow_pos (show 0 < k-i by omega)) (common_pos f c i)
  have pd : 0 < d := Nat.mul_pos f.pos pP
  have hw : 0 < width k := by unfold width; omega
  have hl : 0 < fieldSize H := Nat.mul_pos hH (Nat.pow_pos (Nat.succ_pos _))
  refine ⟨M,64*fieldSize H*width k^4*d,⟨Nat.mul_pos (by omega) pd,?_,?_⟩,?_,?_⟩
  · exact Nat.dvd_trans (Nat.dvd_mul_right _ P) (Nat.dvd_mul_left _ k)
  · intro i hi
    have dv : gram i ∣ P := QueensGrowth.divides_prod
      (List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
    have dm : gram i ∣ M := Nat.dvd_trans dv
      (Nat.dvd_trans (Nat.dvd_mul_left P f.D) (Nat.dvd_mul_left d k))
    exact Nat.mul_div_cancel' (Nat.dvd_trans dm (Nat.dvd_mul_left M (k^3)))
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hl) (Nat.pow_pos hw)) pd
  · unfold M
    ac_rfl

theorem scale_at (cl : Clear f c M) (hi : i ≤ steps k) :
    ScaleAt f c i M (A f c M i*f.D) := by
  unfold ScaleAt
  rw [← Nat.mul_assoc, cl.exactA i hi]
  ac_rfl

theorem start_coefficient (cl : Clear f c M) (hk : 0 < k) :
    ∀ e ∈ QueensOrient.edges k, k*f.D*A f c M 0 * score f c 0 e = M/f.D * f.w e := by
  intro e he
  have den0 : den f c 0 e = (k*f.D)^2 := by
    simp [den,residual,Nat.max_eq_right (show 1 ≤ k*f.D from Nat.mul_pos hk f.pos),Nat.pow_two]
  have z := cl.exactA 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at z
  have pos := Nat.mul_pos (Nat.pow_pos hk (n := 3)) f.pos
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = (k^2*common f c 0*A f c M 0)*f.w e := by
      rw [Nat.mul_right_comm (k^2) (common _ _ _) (A _ _ _ _),
        Nat.mul_assoc (k^2*A _ _ _ _) (common _ _ _) _,Nat.mul_comm (common _ _ _),
        ← cleared f c 0 he,den0, Nat.pow_two (k*f.D), Nat.pow_succ k 2]
      ac_rfl
    _ = _ := by rw [z,Nat.mul_assoc (k^3) f.D,← Nat.mul_assoc f.D,
        Nat.mul_div_cancel' cl.div,Nat.mul_assoc]

#print axioms choose_scale
end QueensV
