import AMGMDefs

/-! Finite, exact entropy calculus. For positive weights w with mass M,
the Shannon entropy of the rational law w/M, exponentiated to the Mth
power, is exactly M^M / ∏ wᵢ^wᵢ. All comparisons below use natural numbers
and cross multiplication. The lists are finite; no floating-point logs. -/

namespace QueensGrowth
open QueensAMGM

theorem le_pow_cancel {x y d : Nat} (hd : 0 < d) (h : x^d ≤ y^d) : x ≤ y :=
  Nat.le_of_not_lt (fun gt => Nat.not_lt.mpr h (Nat.pow_lt_pow_left gt (by omega)))

def moment (w : List Nat) := prod (w.map (fun a => a^a))

def reciprocals (d : Nat) (w : List Nat) :=
  w.flatMap (fun a => List.replicate a (d / a))

private theorem rep_sum (i a : Nat) : (List.replicate i a).sum = i*a := by
  induction i with
  | zero => simp
  | succ i ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem rep_prod (i a : Nat) : prod (List.replicate i a) = a^i := by
  induction i with
  | zero => simp
  | succ i ih => simp [List.replicate_succ, ih, Nat.pow_succ, Nat.mul_comm]

theorem prod_pos {w : List Nat} (h : ∀ a ∈ w, 0 < a) : 0 < prod w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons a w ih => exact Nat.mul_pos (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem divides_prod {a : Nat} {w : List Nat} (ha : a ∈ w) : a ∣ prod w := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem reciprocal_facts (w : List Nat) (d : Nat) (hd : ∀ a ∈ w, a ∣ d) :
    (reciprocals d w).length = w.sum ∧
    (reciprocals d w).sum = w.length * d ∧
    prod (reciprocals d w) * moment w = d^w.sum := by
  induction w with
  | nil => simp [reciprocals, moment]
  | cons a w ih =>
    obtain ⟨dvd,rest⟩ := List.forall_mem_cons.mp hd
    obtain ⟨l,s,p⟩ := ih rest
    change (List.replicate a (d/a) ++ reciprocals d w).length = _ ∧
      (List.replicate a (d/a) ++ reciprocals d w).sum = _ ∧
      prod (List.replicate a (d/a) ++ reciprocals d w) * (a^a * moment w) = _
    refine ⟨by simp only [List.length_append, List.length_replicate, l, List.sum_cons],
      by rw [sum_append, rep_sum, Nat.mul_div_cancel' dvd, s, List.length_cons,
        Nat.succ_mul, Nat.add_comm], ?_⟩
    rw [prod_append, rep_prod, List.sum_cons, Nat.pow_add]
    calc
      _ = ((d/a)^a * a^a) * (prod (reciprocals d w) * moment w) := by ac_rfl
      _ = _ := by rw [← Nat.mul_pow, Nat.div_mul_cancel dvd, p]

#print axioms reciprocal_facts
end QueensGrowth
