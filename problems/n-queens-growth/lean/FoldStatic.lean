import FoldScale

/-!
# Static entropy for the rescaled folded density

The cell moment scales exactly when all weights are multiplied by k.
The normalized slack is at most k times the raw slack, and its total
mass is exactly twice the normalized total edge mass.
-/
namespace QueensFold
open QueensOrient QueensChain QueensMass QueensUpper QueensGreedy
open QueensGrid (Matrix)

variable {k D b z : Nat} {c : Int} {X : Matrix} {f : Density k}

private theorem cell_rescale (fw : f.w = fun e => k * W X c e) :
    initialMoment f = k^(k*S k X c) * (rawCell k X c)^k := by
  rw [← scaled_total fw,initialMoment,moment_map,rawCell,sumW,
    ← mult_power,← power_product,← mult_mul]
  apply mult_congr
  intro e _
  rw [fw,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm (W X c e) k]

private theorem slack_term {u d : Nat} (hk : 0 < k) (le : u ≤ k*d) :
    u^u ≤ k^u * (d^d)^k := by
  by_cases hd : d=0
  · rw [hd,Nat.mul_zero] at le
    rw [hd,Nat.eq_zero_of_le_zero le]
    exact Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos Nat.zero_lt_one)
  have cmp := Nat.pow_le_pow_left le u
  rw [Nat.mul_pow] at cmp
  rw [← Nat.pow_mul,Nat.mul_comm d k]
  exact Nat.le_trans cmp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le))

private theorem slack_rescale (hc : c=0 ∨ c=1) (hs : Strict f c) (hk : 0 < k)
    (fd : f.D = S k X c) (fw : f.w = fun e => k * W X c e) (sum : sumW f = k*f.D)
    (cap : S k X c ≤ k*(4*D)) :
    slackMoment f c ≤ k^(2*(k*S k X c)) * (rawSlack k D X c)^k := by
  have balance := slack_balance hc hs
  rw [sum,Nat.mul_assoc 4] at balance
  have mass : total (indices (2*k)) (fun d => f.D-load f c d) = 2*(k*S k X c) := by
    rw [← fd]
    omega
  rw [slackMoment,← mass,rawSlack,← mult_power,← power_product,← mult_mul]
  apply mult_mono
  intro d _
  refine slack_term hk ?_
  rw [scaled_use fw,fd,Nat.mul_sub]
  exact Nat.sub_le_sub_right cap _

theorem fold_static (hc : c=0 ∨ c=1) (hs : Strict f c) (hk : 0<k)
    (fd : f.D = S k X c) (fw : f.w = fun e => k * W X c e)
    (sum : sumW f = k*f.D) (cap : S k X c ≤ k*(4*D))
    (h : (z*((b+1)^(b+1))^3)^(S k X c) * k^(3*S k X c) * (rawCell k X c * rawSlack k D X c) ≤
      (2*(b^(b+1))^3)^(S k X c) * (S k X c)^(3*S k X c)) :
    StaticAt f c b z := by
  have mass : initialMoment f * slackMoment f c ≤
      k^(3*(k*S k X c)) * (rawCell k X c * rawSlack k D X c)^k := by
    rw [cell_rescale fw]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (slack_rescale hc hs hk fd fw sum cap))
      (Nat.le_of_eq ?_)
    rw [show 3*(k*S k X c) = k*S k X c+2*(k*S k X c) by omega,
      Nat.pow_add,Nat.mul_pow]
    ac_rfl
  unfold StaticAt
  rw [fd]
  refine Nat.le_trans (Nat.mul_le_mul_left _ mass) ?_
  refine Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.le_trans (Nat.pow_le_pow_left h k) (Nat.le_of_eq ?_)) <;>
    simp only [Nat.mul_pow,← Nat.pow_mul,show 3*(k*S k X c) = 3*S k X c*k by ac_rfl] <;> ac_rfl

#print axioms fold_static
end QueensFold
