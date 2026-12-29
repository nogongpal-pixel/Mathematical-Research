import WeightProduct

/-!
# A factorial lower bound for the residual product

The values kD − iℓ are left endpoints of blocks of ℓ consecutive falling
factors. In each block the left endpoint majorizes every subsequent term.
The last loss(k) omitted blocks are bounded by kD per factor. This is an
integer form of the one-sided logarithmic Riemann sum comparison, valid
also at zero load and at a fully saturated label.
-/
namespace QueensGreedy
open QueensChain QueensOrient QueensUpper QueensMass
open QueensGrowth (loss steps step_sum fact_pos)
open QueensPerm (fact)

private theorem block (x l : Nat) : fact x ≤ (max 1 x)^l * fact (x-l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have part : fact (x-l) ≤ max 1 x * fact (x-(l+1)) := by
      cases e : x-l with
      | zero =>
        rw [show x-(l+1)=0 by omega,fact,Nat.mul_one]
        exact Nat.le_max_left _ _
      | succ j =>
        rw [show x-(l+1)=j by omega,fact]
        exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ part)

private theorem by_blocks (x l s : Nat) :
    fact x ≤ (mult (List.range s) (fun i => max 1 (x-i*l)))^l * fact (x-s*l) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [mult_succ,Nat.mul_pow,Nat.succ_mul,Nat.mul_assoc,← Nat.sub_sub]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ (block _ _))

variable {k : Nat} {c : Int}

theorem one_residual (hk : 0 < k) (f : Density k) (c d : Int) :
    fact (k*f.D) ≤ byLabel f c d ^ load f c d *
      ((k*f.D)^(loss k * load f c d) * fact (k*(f.D-load f c d))) := by
  let l := load f c d
  let x := k*f.D
  have pos : 0 < x := Nat.mul_pos hk f.pos
  have trunc : (x-steps k*l)-loss k*l = k*(f.D-l) := by
    rw [Nat.sub_sub,← Nat.add_mul,step_sum,Nat.mul_sub]
  have extra := block (x-steps k*l) (loss k*l)
  rw [trunc] at extra
  have le : max 1 (x-steps k*l) ≤ x := by omega
  exact Nat.le_trans (by_blocks x l (steps k)) (Nat.mul_le_mul_left _
    (Nat.le_trans extra (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))))

def slackFactorial (f : Density k) (c : Int) :=
  mult (indices (2*k)) (fun d => fact (k*(f.D-load f c d)))

def cost (f : Density k) (c : Int) :=
  (k*f.D)^(loss k * (2*sumW f)) * slackFactorial f c

theorem cost_pos (hk : 0 < k) (f : Density k) (c : Int) : 0 < cost f c :=
  Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hk f.pos)) (mult_pos fun _ _ => fact_pos _)

theorem residual_ratio (hk : 0 < k) (hc : c=0 ∨ c=1) (f : Density k) :
    fact (k*f.D)^(4*k) ≤ residualProduct f c * cost f c := by
  have factors : (k*f.D)^(loss k * (2*sumW f)) =
      mult (indices (2*k)) (fun d => (k*f.D)^(loss k * load f c d)) := by
    rw [Nat.pow_mul,← load_sum hc,← mult_power]
    exact mult_congr fun _ _ => (Nat.pow_mul _ _ _).symm
  have len : (indices (2*k)).length = 4*k := by rw [indices_length]; omega
  rw [residualProduct,cost,factors,slackFactorial,← mult_mul,← mult_mul,
      ← len,← mult_const]
  exact mult_mono (fun d _ => one_residual hk f c d)

#print axioms residual_ratio
end QueensGreedy
