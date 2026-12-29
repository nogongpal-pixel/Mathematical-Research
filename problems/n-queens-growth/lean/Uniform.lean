import UniformBase
import Marginal

/-!
# Mean arity at every exposure step

A perfect history covers 2k primary and 2k auxiliary vertices. A real
edge contributes four to the arity, an auxiliary edge two. Thus the sum of
arities is 8k and the sum of deficits from four is 4k. Every position
has the same average by uniformity under prefix reversals.
-/
namespace QueensPadding
open QueensChain QueensOrient

variable {k : Nat} {c : Int}

private theorem arity_sum (X : List AugEdge) :
    total X arity = 2*(X.flatMap primaries).length + 2*(X.flatMap dummies).length ∧
    total X (fun e => 4-arity e) = 2*(X.flatMap dummies).length := by
  induction X with
  | nil => exact ⟨rfl,rfl⟩
  | cons x X ih =>
    cases x <;>
      simp only [total_cons,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
        arity,primaries,dummies] at ih ⊢ <;> omega

theorem ordered_uniform (hc : c=0 ∨ c=1) (f : AugEdge → Nat) (i : Nat) (hi : i < 3*k) :
    (3*k) * total (ordered k c) (fun X => f (nextAt i X)) =
      total (ordered k c) (fun X => total X f) := by
  apply uniform_total (nd_ordered k hc) (fun _ h => (ordered_properties hc h).2) _ f i hi
  intro X hX Y perm
  obtain ⟨S,hS,p⟩ := mem_ordered.mp hX
  exact mem_ordered.mpr ⟨S,hS,perm.trans p⟩

theorem arity_at (hc : c=0 ∨ c=1) (i : Nat) (hi : i < 3*k) :
    (3*k) * total (ordered k c) (fun X => arity (nextAt i X)) =
      (ordered k c).length * (8*k) := by
  rw [ordered_uniform hc arity i hi, ← total_const]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro X hX
  have h := ordered_perfect hc hX
  rw [(arity_sum X).1,h.prim.length_eq,h.aux.length_eq,indices_length]
  omega

theorem deficit_at (hc : c=0 ∨ c=1) (i : Nat) (hi : i < 3*k) :
    (3*k) * total (ordered k c) (fun X => 4-arity (nextAt i X)) =
      (ordered k c).length * (4*k) := by
  rw [ordered_uniform hc (fun e => 4-arity e) i hi, ← total_const]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro X hX
  have h := ordered_perfect hc hX
  rw [(arity_sum X).2,h.aux.length_eq,indices_length]
  omega

theorem arity_thirds (hc : c=0 ∨ c=1) (i : Nat) (hi : i < 3*k) :
    3 * total (ordered k c) (fun X => arity (nextAt i X)) = 8 * (ordered k c).length := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < k by omega)
  rw [Nat.mul_right_comm 3, arity_at hc i hi]
  ac_rfl

theorem deficit_thirds (hc : c=0 ∨ c=1) (i : Nat) (hi : i < 3*k) :
    3 * total (ordered k c) (fun X => 4 - arity (nextAt i X)) = 4 * (ordered k c).length := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < k by omega)
  rw [Nat.mul_right_comm 3, deficit_at hc i hi]
  ac_rfl

end QueensPadding
