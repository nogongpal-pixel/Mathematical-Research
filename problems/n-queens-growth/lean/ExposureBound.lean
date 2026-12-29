import Chain
import ShiftBound
import Marginal
import Sharp

/-! Exact finite upper bound. The only loss in the product of expected
normalizers is at most 2^k after raising to the d-th power. -/
namespace QueensUpper
open QueensPadding QueensChain QueensShift QueensPerm
variable {k d T E : Nat} {c : Int}

def z (K T E i : Nat) := T * (K-i)^4 + E * K^4

theorem norm_product (hd : 0 < d) (hk : scale d ≤ k) (h : E * threshold d ≤ T) :
    mult (List.range (3*k)) (z (3*k) T E) ^ d ≤
      2^k * (T^(3*k) * fact (3*k)^4)^d := by
  have a := scale_error hd hk h
  have b : ∀ i < 3*k, z (3*k) T E i ≤ T*((3*k-i) + offset k d)^4 := by
    intro i _
    refine Nat.le_trans (Nat.add_le_add_left a (T*(3*k-i)^4)) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (fourth _ _)
  have est := Nat.pow_le_pow_left (normalizer_product (offset k d) T (3*k) _ b) d
  rw [Nat.mul_pow, ← Nat.pow_mul (rise _ _)] at est
  refine Nat.le_trans est ?_
  rw [Nat.mul_pow _ (fact _ ^ 4), ← Nat.pow_mul (fact _), Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (shifted_bound k hd)

def score (k : Nat) (c : Int) (q : AugEdge → Nat) :=
  cumulative (ordered k c) (fun i => cost (3*k) i q) (3*k)

def baseline (k T : Nat) := T^(3*k) * fact (3*k)^4

theorem weighted_bound (hc : c = 0 ∨ c = 1) (hd : 0 < d) (hk : scale d ≤ k)
    {S : List AugEdge} (q : AugEdge → Nat)
    (nd : S.Nodup) (allow : ∀ e ∈ S, Allowed k e)
    (sup : ∀ X ∈ ordered k c, ∀ e ∈ X, e ∈ S)
    (small : ∀ X : List AugEdge, (∀ e ∈ X, e ∈ S) → X.Nodup → X.length ≤ 11*k →
      (X.map q).sum ≤ E) (h : E * threshold d ≤ QueensChain.total S q) :
    let N := (ordered k c).length
    (N^d)^N * score k c q ^ d ≤
      (2^k * baseline k (QueensChain.total S q) ^ d)^N := by
  let T := QueensChain.total S q
  have a := chain (ordered k c) (fun i => cost (3*k) i q) (active c S)
    (z (3*k) T E) (3*k) (nd_ordered k hc) (fun _ hx => (ordered_properties hc hx).2)
    (chosen_active hc sup)
    (fun _ hi => expected_bound hc (Nat.le_of_lt hi) nd allow small)
  have b := Nat.pow_le_pow_left a d
  rw [Nat.mul_pow, QueensGrowth.pow_flip (ordered k c).length,
      QueensGrowth.pow_flip (mult _ _)] at b
  exact Nat.le_trans b (Nat.pow_le_pow_left (norm_product hd hk h) _)

#print axioms weighted_bound
end QueensUpper
