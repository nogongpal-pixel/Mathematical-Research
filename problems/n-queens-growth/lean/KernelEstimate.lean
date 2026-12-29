import KernelOdds
import Deviation

namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensGrowth QueensPerm
variable {k m : Nat} {c : Int} {f : Density k}

def reference (f : Density k) (i : Nat) (e : Cell) :=
  if i < steps k ∧ e ∈ edges k then f.w e else 0

def Accuracy (f : Density k) (c : Int) : Prop :=
  deficit k (law f c) (k*f.D) (reference f) ≤ loss k * (law f c).mass * (k*f.D)

/-- An inequality on the initial weights alone. No path probabilities
or successful histories occur in the two deterministic products. -/
def Ideal (f : Density k) (c : Int) (m : Nat) : Prop :=
  (target k c m * fact (steps k) ^ (8*m))^(k*f.D) *
      weightedProduct k (reference f) (base f) ^ (8*m) ≤
    (2^(k/4)*(2^k)^(8*m))^(k*f.D) *
      weightedProduct k (reference f) (lower f c) ^ (8*m)

def Rare (f : Density k) (c : Int) : Prop :=
  let L := law f c
  QueensChain.total (L.paths.filter (fun p => !keep k c p)) L.weight *
    (width k * width k) ≤ L.mass

theorem explicit_board (large : 2^(192*m) ≤ k) (acc : Accuracy f c)
    (ideal : Ideal f c m) (fail : Rare f c) :
    BoardEstimate k c m (score f c) (stop f c) (score_pos f c) (lower f c) (base f) := by
  have hk := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  exact ⟨fun i _ e _ => base_pos f hk i e, fun p hp i _ e he => inverse_score f c hp he, fail,
    event_of_deficit (Nat.mul_pos hk f.pos) large (fun i _ e _ => base_pos f hk i e)
      (fun i _ e _ => odds_range f c hk i e) acc ideal⟩

theorem explicit_marginal (large : 2^(192*m) ≤ k) (acc : Accuracy f c)
    (ideal : Ideal f c m) (fail : Rare f c) : MarginalEstimate k c m :=
  marginal_of_board (explicit_board large acc ideal fail)

#print axioms explicit_marginal
end QueensGreedy
