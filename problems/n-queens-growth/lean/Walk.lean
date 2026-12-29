import WalkBranch

/-!
# The stopped law exists for every finite transition rule

The recursive construction produces a duplicate-free finite support
and positive integer weights, including when all paths stop before the
horizon. Prefix probabilities follow the transition score ratios
exactly. After a stop the null symbol is forced.
-/
namespace QueensWalk
open QueensChain

variable {α : Type} [DecidableEq α] {K : Nat} {r : Rule α} {C : α → Law α}

theorem leaf_spec (h : 0 < K → r.moves [] = []) : Spec K r leaf := by
  refine ⟨by simp [leaf],?_,Nat.zero_lt_one,?_,?_,?_,?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Nat.zero_lt_one
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Nat.zero_le _
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    intro i e he
    contradiction
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact h
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    intro i e he
    contradiction

theorem branch_spec (nonempty : r.moves [] ≠ [])
    (child : ∀ e ∈ r.moves [], Spec K (r.after e) (C e)) :
    Spec (K+1) r (branch r C) := by
  have mass : ∀ e ∈ r.moves [], 0 < (C e).mass := fun e he => (child e he).mass
  refine ⟨branch_nd (fun e he => (child e he).nd),?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨e,he,q,hq,rfl⟩ := branch_mem.mp hp
    exact Nat.mul_pos ((child e he).pos q hq) (factor_pos mass he)
  · rw [branch_mass]
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact Nat.mul_pos (Nat.lt_of_lt_of_le (r.positive [] e he) (term_le he _)) (common_pos mass)
  · intro p hp
    obtain ⟨e,he,q,hq,rfl⟩ := branch_mem.mp hp
    exact Nat.succ_le_succ ((child e he).len q hq)
  · intro p hp i x hx
    obtain ⟨e,he,q,hq,rfl⟩ := branch_mem.mp hp
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at hx
      obtain rfl := Option.some.inj hx
      exact he
    | succ i =>
      rw [List.take_succ_cons]
      exact (child e he).step q hq i x (by simpa using hx)
  · intro p hp ht
    obtain ⟨e,he,q,hq,rfl⟩ := branch_mem.mp hp
    exact (child e he).stop q hq (Nat.lt_of_succ_lt_succ ht)
  · intro p hp i x hx
    obtain ⟨e,he,q,hq,rfl⟩ := branch_mem.mp hp
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at hx
      obtain rfl := Option.some.inj hx
      exact branch_head C he q
    | succ i =>
      rw [List.take_succ_cons,branch_prefix C he (i+1),branch_prefix C he i,
          ← Nat.mul_assoc,← Nat.mul_assoc]
      exact congrArg (· * factor r C e) ((child e he).ratio q hq i x (by simpa using hx))

theorem run_spec (K : Nat) (r : Rule α) : Spec K r (run K r) := by
  induction K generalizing r with
  | zero => exact leaf_spec (by omega)
  | succ K ih =>
    rw [run]
    split
    · rename_i h
      exact leaf_spec (fun _ => h)
    · rename_i h
      exact branch_spec h (fun e _ => ih (r.after e))

theorem inverse_run {a b : Nat → α → Nat}
    (bound : ∀ p ∈ (run K r).paths, ∀ i < K, ∀ e, p[i]? = some e →
      a i e * r.score (p.take i) e ≤
      b i e * total (r.moves (p.take i)) (r.score (p.take i))) :
    InverseBound (run K r).paths (run K r).weight K a b := (run_spec K r).inverse bound

#print axioms run_spec
#print axioms inverse_run
end QueensWalk
