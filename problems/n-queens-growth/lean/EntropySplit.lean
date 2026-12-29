import Entropy

/-!
# Entropy under conditioning on success

The lists s and f are the positive integer masses on successful and
failed outcomes respectively. Let S and F be their sums and M = S+F.
The cost of discarding failures is bounded by M binary digits for the
success flag plus F log₂ |f| binary digits for the failed outcome.
These bounds are expressed by raising to integer powers throughout.
-/

namespace QueensGrowth
open QueensAMGM

theorem moment_append (s f : List Nat) : moment (s ++ f) = moment s * moment f := by
  rw [moment,List.map_append,prod_append]
  rfl

theorem moment_le_self (w : List Nat) : moment w ≤ w.sum ^ w.sum := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    rw [List.sum_cons, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))

theorem binary_entropy (s f : Nat) :
    (s + f)^(s + f) ≤ 2^(s + f) * (s^s * f^f) := by
  by_cases hs : s = 0
  · subst s
    simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  by_cases hf : f = 0
  · subst f
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have h := entropy_bound [s,f] (by
    simp [Nat.pos_of_ne_zero hs, Nat.pos_of_ne_zero hf])
  simpa only [List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,
    moment,List.map_cons,List.map_nil,prod_cons,prod_nil,Nat.mul_one] using h

def failureCost (s f : List Nat) : Nat := 2^(s.sum + f.sum) * f.length ^ f.sum

theorem entropy_split (s f : List Nat) (pos : ∀ a ∈ f, 0 < a) :
    (s.sum + f.sum) ^ (s.sum + f.sum) ≤
      failureCost s f * (s.sum ^ s.sum) * moment f := by
  refine Nat.le_trans (binary_entropy s.sum f.sum) ?_
  refine Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (entropy_bound f pos))) ?_
  unfold failureCost
  exact Nat.le_of_eq (by ac_rfl)

/-- Transfer an exponentiated lower bound on entropy to the successful
sublaw, charging the failure cost to the new denominator z. -/
theorem entropy_success {s f : List Nat} {x y z d : Nat}
    (pos : ∀ a ∈ f, 0 < a) (y0 : 0 < y) (yz : y ≤ z)
    (budget : y ^ s.sum * failureCost s f ^ d ≤ z ^ s.sum)
    (est : x ^ (s ++ f).sum * moment (s ++ f) ^ d ≤
      y ^ (s ++ f).sum * ((s ++ f).sum ^ (s ++ f).sum) ^ d) :
    x ^ s.sum * moment s ^ d ≤ z ^ s.sum * (s.sum ^ s.sum) ^ d := by
  rcases Nat.le_or_ge x y with xy | yx
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_trans xy yz) _)
      (Nat.pow_le_pow_left (moment_le_self s) _)
  rw [sum_append, moment_append] at est
  apply Nat.le_of_mul_le_mul_right (c := y^f.sum * moment f ^ d) _
    (Nat.mul_pos (Nat.pow_pos y0) (Nat.pow_pos (moment_pos f pos)))
  calc
    _ ≤ (x ^ s.sum * moment s ^ d) * (x ^ f.sum * moment f ^ d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left yx _))
    _ = x ^ (s.sum+f.sum) * (moment s * moment f) ^ d := by
      rw [Nat.pow_add,Nat.mul_pow]; ac_rfl
    _ ≤ _ := est
    _ ≤ y ^ (s.sum+f.sum) *
        (failureCost s f * (s.sum^s.sum) * moment f) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (entropy_split s f pos) _)
    _ = (y ^ s.sum * failureCost s f ^ d) *
        ((s.sum ^ s.sum) ^ d * (y ^ f.sum * moment f ^ d)) := by
      rw [Nat.pow_add,Nat.mul_pow,Nat.mul_pow]; ac_rfl
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ budget)

#print axioms entropy_success
end QueensGrowth
