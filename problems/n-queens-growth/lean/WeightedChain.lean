import Sums

/-!
# A weighted entropy chain rule for stopped paths

The K symbols of p are p[i]? for i = 0,...,K−1. This is a fixed-length
word in Option α with none at every step after stopping. Comparing
prefixes via take therefore also works for variable stopping times.
The conditional probability of the observed next symbol is the new
prefix mass divided by the old prefix mass.
-/

namespace QueensChain
open QueensGrowth QueensAMGM
variable {α : Type}

theorem next_prefix (i : Nat) (p q : List α) :
    p.take (i+1) = q.take (i+1) ↔ p.take i = q.take i ∧ p[i]? = q[i]? := by
  constructor
  · intro h
    have a := congrArg (List.take i) h
    have b := congrArg (fun x : List α => x[i]?) h
    simp only [List.take_take, Nat.min_eq_left (Nat.le_succ i)] at a
    simp only [List.getElem?_take_of_lt (Nat.lt_succ_self i)] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    rw [List.take_succ,List.take_succ,a,b]

private theorem weighted_const (ps : List α) (w : α → Nat) (M : Nat) :
    mult ps (fun p => M ^ w p) = M ^ total ps w := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [mult_cons, total_cons, Nat.pow_add, ih]

private theorem snoc_product (r : Nat → Nat) (K : Nat) :
    mult (List.range (K+1)) r = mult (List.range K) r * r K := by
  rw [List.range_succ,mult,List.map_append,prod_append]
  simp only [List.map_cons,List.map_nil,prod_cons,prod_nil,Nat.mul_one,mult]

theorem telescope (r : Nat → Nat) (K : Nat) :
    mult (List.range K) r * r K =
      mult (List.range K) (fun i => r (i+1)) * r 0 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [snoc_product,snoc_product,ih]
    ac_rfl

variable [DecidableEq α] {ps : List (List α)} {w : List α → Nat} {K : Nat}

/-- Rᵢ(p), the total mass of the observed prefix. -/
def prefixMass (ps : List (List α)) (w : List α → Nat) (i : Nat) (p : List α) :=
  total ps (fun q => if q.take i = p.take i then w q else 0)

theorem prefix_step (ps : List (List α)) (w : List α → Nat) (i : Nat) (p : List α) :
    prefixMass ps w (i+1) p = total ps (fun q =>
      if q.take i = p.take i ∧ q[i]? = p[i]? then w q else 0) := by
  simp only [prefixMass,next_prefix]

theorem prefix_positive (pos : ∀ p ∈ ps, 0 < w p) (i : Nat) (p : List α) (hp : p ∈ ps) :
    0 < prefixMass ps w i p := by
  refine Nat.lt_of_lt_of_le ?_ (term_le hp _)
  simpa only [if_pos rfl] using pos p hp

theorem prefix_start (ps : List (List α)) (w : List α → Nat) (p : List α) :
    prefixMass ps w 0 p = total ps w := by
  simp [prefixMass]

theorem prefix_end (nd : ps.Nodup) (len : ∀ p ∈ ps, p.length ≤ K)
    (w : List α → Nat) (p : List α) (hp : p ∈ ps) :
    prefixMass ps w K p = w p := by
  calc
    _ = total ps (fun q => indicator q p * w p) := by
      apply congrArg List.sum
      refine List.map_congr_left ?_
      intro q hq
      rw [List.take_of_length_le (len q hq),List.take_of_length_le (len p hp)]
      by_cases e : q = p <;> simp [indicator,e]
    _ = w p := by rw [total_mul,unique_hit nd hp,Nat.one_mul]

/-- A stage multiplies the prefix masses, each raised to its path's weight. -/
def stage (ps : List (List α)) (w : List α → Nat) (i : Nat) :=
  mult ps (fun p => prefixMass ps w i p ^ w p)

def chainNumer (ps : List (List α)) (w : List α → Nat) (K : Nat) :=
  mult (List.range K) (stage ps w)

def chainDenom (ps : List (List α)) (w : List α → Nat) (K : Nat) :=
  mult (List.range K) (fun i => stage ps w (i+1))

theorem stage_pos (pos : ∀ p ∈ ps, 0 < w p) (i : Nat) : 0 < stage ps w i :=
  mult_pos (fun p hp => Nat.pow_pos (prefix_positive pos i p hp))

theorem stage_start (ps : List (List α)) (w : List α → Nat) :
    stage ps w 0 = total ps w ^ total ps w := by
  simp only [stage,prefix_start,weighted_const]

theorem stage_end (nd : ps.Nodup) (len : ∀ p ∈ ps, p.length ≤ K) (w : List α → Nat) :
    stage ps w K = moment (ps.map w) := by
  rw [moment,List.map_map]
  exact mult_congr (g := fun p => (w p) ^ w p)
    (fun p hp => congrArg (fun t => t ^ w p) (prefix_end nd len w p hp))

/-- Exponentiated chain rule. No division or rounding of conditional
probabilities occurs, even for nonuniform rational laws. -/
theorem weighted_chain (nd : ps.Nodup) (len : ∀ p ∈ ps, p.length ≤ K) (w : List α → Nat) :
    chainNumer ps w K * moment (ps.map w) =
      chainDenom ps w K * (total ps w ^ total ps w) := by
  rw [← stage_end nd len,← stage_start]
  exact telescope (stage ps w) K

theorem chain_transfer {x y d : Nat} (nd : ps.Nodup) (len : ∀ p ∈ ps, p.length ≤ K)
    (pos : ∀ p ∈ ps, 0 < w p)
    (est : x ^ total ps w * chainDenom ps w K ^ d ≤
      y ^ total ps w * chainNumer ps w K ^ d) :
    x ^ total ps w * moment (ps.map w) ^ d ≤
      y ^ total ps w * (total ps w ^ total ps w) ^ d := by
  have hp : 0 < chainDenom ps w K := mult_pos (fun _ _ => stage_pos pos _)
  apply Nat.le_of_mul_le_mul_right (c := chainDenom ps w K ^ d) _ (Nat.pow_pos hp)
  rw [Nat.mul_right_comm]
  refine Nat.le_trans (Nat.mul_le_mul_right _ est) (Nat.le_of_eq ?_)
  rw [Nat.mul_assoc, ← Nat.mul_pow, weighted_chain nd len,Nat.mul_pow]
  ac_rfl

#print axioms weighted_chain
#print axioms chain_transfer
end QueensChain
