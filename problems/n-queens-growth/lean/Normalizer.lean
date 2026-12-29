import Active
import Sums

/-! Upper bound on the expected reference normalizer after i exposures.
For integer weights q and K = 3k, multiply all terms by (K-i)^4.
The exceptional-mass parameter E is a uniform bound on the weight of
any at most 11k candidates, not a probabilistic assumption. -/

namespace QueensPadding
open QueensChain QueensPerm QueensExposure

variable {k i E : Nat} {c : Int} {M S : List AugEdge} {q : AugEdge → Nat}

theorem total_filter {α : Type} (S : List α) (p : α → Bool) (f : α → Nat) :
    total (S.filter p) f = total S (fun e => if p e then f e else 0) := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    cases h : p e <;> simp [h, ih]

theorem total_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → Nat) :
    total (L.flatMap f) g = total L (fun x => total (f x) g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, total_cons, ← ih]
    simp only [total, List.map_append, QueensAMGM.sum_append]

theorem active_interchange (c : Int) (i : Nat) (M S : List AugEdge) (f : AugEdge → Nat) :
    total (permute M) (fun X => total (active c S (X.take i)) f) =
    total S (fun e => (avoiding (free c e) i M).length * f e) := by
  simp only [active, total_filter]
  rw [interchange]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro e _
  rw [← total_filter (permute M) (fun X => (X.take i).all (free c e)) (fun _ => f e),
    total_const]
  rfl

private theorem edge_estimate (hc : c=0 ∨ c=1) (hm : M ∈ padded k c) (hi : i ≤ 3*k)
    (q : AugEdge → Nat) {e : AugEdge} (he : Allowed k e) (ex : AugEdge → Bool)
    (spec : ∀ e, ex e = true ↔ Exceptional c M e) :
    (avoiding (free c e) i M).length * cost (3*k) i q e ≤
    (q e * (3*k-i)^4 + (if ex e then q e else 0) * (3*k)^4) * fact (3*k) := by
  have ha : arity e + (4-arity e) = 4 := by cases e <;> rfl
  unfold cost
  cases h : ex e with
  | true =>
    have b : (avoiding (free c e) i M).length ≤ fact (3*k) := by
      rw [← (padded_properties hc hm).2, ← length_permute]
      exact List.length_filter_le _ _
    simp only [if_true]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    have step := Nat.pow_le_pow_left (Nat.sub_le (3*k) i) (4-arity e)
    calc
      _ ≤ fact (3*k) * (q e * (3*k)^(arity e) * (3*k)^(4-arity e)) :=
        Nat.mul_le_mul b (Nat.mul_le_mul_left _ step)
      _ = _ := by rw [Nat.mul_assoc (q e), ← Nat.pow_add, ha]; ac_rfl
  | false =>
    have hn : ¬ Exceptional c M e := fun x => Bool.false_ne_true (h.symm.trans ((spec e).mpr x))
    have b := available_bound hc hm he hn hi
    simp only [Bool.false_eq_true, if_false, Nat.zero_mul, Nat.add_zero]
    calc
      _ = ((avoiding (free c e) i M).length * (3*k)^arity e) *
           (q e * (3*k-i)^(4-arity e)) := by ac_rfl
      _ ≤ (fact (3*k) * (3*k-i)^arity e) * (q e * (3*k-i)^(4-arity e)) :=
        Nat.mul_le_mul_right _ b
      _ = (q e * ((3*k-i)^arity e * (3*k-i)^(4-arity e))) * fact (3*k) := by ac_rfl
      _ = _ := by rw [← Nat.pow_add,ha]

theorem fixed_bound (hc : c=0 ∨ c=1) (hm : M ∈ padded k c) (hi : i ≤ 3*k)
    (nd : S.Nodup) (allow : ∀ e ∈ S, Allowed k e)
    (small : ∀ X : List AugEdge, (∀ e ∈ X, e ∈ S) → X.Nodup → X.length ≤ 11*k →
      (X.map q).sum ≤ E) :
    total (permute M) (fun X => total (active c S (X.take i)) (cost (3*k) i q)) ≤
    (total S q * (3*k-i)^4 + E * (3*k)^4) * fact (3*k) := by
  classical
  let ex := fun e => decide (Exceptional c M e)
  have spec : ∀ e, ex e = true ↔ Exceptional c M e := fun _ => by simp only [ex, decide_eq_true_eq]
  have sub : ∀ e ∈ S.filter ex, e ∈ S := fun _ h => (List.mem_filter.mp h).1
  have exlen := exceptional_bound hc hm (nd.filter ex) (fun e h =>
    ⟨allow _ (sub e h), (spec e).mp (List.mem_filter.mp h).2⟩)
  have mass : total (S.filter ex) q ≤ E := small _ sub (nd.filter ex) exlen
  rw [total_filter] at mass
  rw [active_interchange]
  refine Nat.le_trans (total_le fun e h => edge_estimate hc hm hi q (allow e h) ex spec) ?_
  rw [total_mul,total_add,total_mul,total_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ mass) _)

theorem expected_bound (hc : c=0 ∨ c=1) (hi : i ≤ 3*k)
    (nd : S.Nodup) (allow : ∀ e ∈ S, Allowed k e)
    (small : ∀ X : List AugEdge, (∀ e ∈ X, e ∈ S) → X.Nodup → X.length ≤ 11*k →
      (X.map q).sum ≤ E) :
    ((ordered k c).map fun X => ((active c S (X.take i)).map (cost (3*k) i q)).sum).sum ≤
      (ordered k c).length * ((S.map q).sum * (3*k-i)^4 + E * (3*k)^4) := by
  change total ((padded k c).flatMap permute) (fun X =>
    total (active c S (X.take i)) (cost (3*k) i q)) ≤ _
  rw [total_flatMap]
  refine Nat.le_trans (total_le fun _ hm => fixed_bound hc hm hi nd allow small) ?_
  rw [total_const, length_padded k hc, length_ordered k hc]
  unfold total
  exact Nat.le_of_eq (by ac_rfl)

#print axioms expected_bound
end QueensPadding
