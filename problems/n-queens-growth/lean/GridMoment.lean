import GridAdmissible

/-!
# Cell and diagonal slack moments

Every real edge gives eight matrix entries equal to its marginal. A
positive diagonal label contributes four copies of twice its slack, from
the two signs in each of the two families. The center requires a separate
factor, both for its cell weight and its two diagonal slack weights.
-/

namespace QueensGrid
open QueensGeometry QueensOrient QueensPadding QueensChain QueensUpper QueensMass
open QueensGrowth (moment)

variable {k : Nat} {c : Int} {f : Cell → Int}

def centerCell (N : Nat) (c : Int) := if c=0 then (2*N)^(2*N) else 1
def centerLine (N : Nat) (c : Int) := if c=0 then 1 else (2*N)^(2*N)

private theorem same_factors {a b c d : Nat} (h : a = c) (g : b = d) : a*b = c*d := by rw [h,g]

theorem cell_moment (k : Nat) (c : Int) :
    cellMoment (lifted k c) = (realEnergy k c)^8 * centerCell (mass k c) c := by
  rw [cellMoment,lifted,moment_map,mult_append,rings,mult_flatMap,realEnergy,moment_map,
    ← power_product]
  apply same_factors
  · apply mult_congr
    intro p _
    rw [patch,mult_map]
    dsimp only
    rw [mult_const]
    rfl
  · unfold centerCell middle
    split <;> simp

private theorem twice_moment (s : Nat) : (2*s)^(2*s) = (2^s)^2 * (s^s)^2 := by
  rw [Nat.mul_pow,Nat.mul_comm 2 s,Nat.pow_mul,Nat.pow_mul]

theorem side_moment (hc : c=0 ∨ c=1) (k : Nat) :
    mult (indices (2*k)) (fun d => (2*slack k c d)^(2*slack k c d)) =
      (2^(mass k c * (2*k)))^2 * (slackEnergy k c)^2 := by
  rw [slackEnergy,moment_map,← power_product]
  have h : mass k c * (2*k) = total (indices (2*k)) (slack k c) := (slack_total hc k).symm
  rw [h, ← mult_power, ← power_product, ← mult_mul]
  exact mult_congr (fun _ _ => twice_moment _)

private theorem diag_slack (hc : c=0 ∨ c=1) (hf : Diagonal f) {d e : Int}
    (hd : d ∈ indices (2*k)) (he : e=d ∨ e= -d) :
    2*mass k c - load (lifted k c) f (2*e) = 2*slack k c d := by
  have pos := mem_indices.mp hd
  rw [diagonal_load hc hf,if_neg (by omega),show (e.natAbs : Int) = d by omega]
  unfold slack mass
  omega

theorem line_moment (hc : c=0 ∨ c=1) (hf : Diagonal f) (k : Nat) :
    lineMoment (4*k) (2*mass k c) (lifted k c) f =
      ((2^(mass k c * (2*k)))^2 * (slackEnergy k c)^2)^2 * centerLine (mass k c) c := by
  have h : positiveLabels (4*k) = indices (2*k) := by
    rw [positiveLabels,indices,show 4*k = 2*(2*k) by omega]
  rw [lineMoment,moment_map,signedLabels,h,mult_append,mult_append,mult_map,
      ← side_moment hc k,Nat.pow_two]
  apply same_factors
  · apply same_factors
    · apply mult_congr
      intro d hd
      rw [diag_slack hc hf hd (.inl rfl)]
    · apply mult_congr
      intro d hd
      rw [show d.neg = -d by rfl,diag_slack hc hf hd (.inr rfl)]
  · rw [mult_cons,mult_nil,Nat.mul_one,diagonal_load hc hf]
    unfold centerLine
    by_cases e : c=0 <;> simp [e]

end QueensGrid
