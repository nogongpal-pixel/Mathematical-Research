import Walk

/-!
# All transition masses of the stopped walk

Every available symbol has an extension to a full stopped trace,
including symbols other than the one observed on the witness path.
A trace that has stopped has only the null symbol in all later
positions. The prefix-mass identity includes unavailable edges.
-/
namespace QueensWalk
open QueensChain

variable {α : Type} [DecidableEq α] {K i : Nat} {r : Rule α} {L : Law α}
  {p x : List α} {e : α}

def transitionMass (L : Law α) (i : Nat) (p : List α) (e : α) :=
  total L.paths (fun x => if x.take i = p.take i ∧ x[i]? = some e then L.weight x else 0)

theorem exists_path (K : Nat) (r : Rule α) : ∃ p, p ∈ (run K r).paths := by
  refine List.exists_mem_of_ne_nil _ ?_
  intro empty
  have h := (run_spec K r).mass
  rw [empty,total_nil] at h
  exact Nat.lt_irrefl _ h

theorem next_support (hp : p ∈ (run K r).paths) (hi : i < K) :
    e ∈ r.moves (p.take i) ↔
      ∃ x ∈ (run K r).paths, x.take i = p.take i ∧ x[i]? = some e := by
  constructor
  · intro he
    induction K generalizing r p i with
    | zero => omega
    | succ K ih =>
      by_cases h : r.moves [] = []
      · rw [run, if_pos h] at hp
        obtain rfl := List.mem_singleton.mp hp
        rw [List.take_nil,h] at he
        contradiction
      rw [run,if_neg h] at hp ⊢
      obtain ⟨a,ha,q,hq,rfl⟩ := branch_mem.mp hp
      cases i with
      | zero =>
        obtain ⟨y,hy⟩ := exists_path K (r.after e)
        exact ⟨e :: y,branch_mem.mpr ⟨e,he,y,hy,rfl⟩,rfl,rfl⟩
      | succ i =>
        rw [List.take_succ_cons] at he
        obtain ⟨y,hy,eq,ye⟩ := ih (r:=r.after a) hq (Nat.lt_of_succ_lt_succ hi) he
        exact ⟨a::y,branch_mem.mpr ⟨a,ha,y,hy,rfl⟩,
          by rw [List.take_succ_cons,List.take_succ_cons,eq],ye⟩
  · rintro ⟨y,hy,h,ye⟩
    rw [← h]
    exact (run_spec K r).step y hy i e ye

theorem transition_eq (L : Law α) (eq : x.take i = p.take i) (he : x[i]? = some e) :
    transitionMass L i p e = prefixMass L.paths L.weight (i+1) x := by
  rw [prefix_step,eq,he]
  rfl

theorem Spec.unavailable (h : Spec K r L) (i : Nat) (p : List α)
    (he : e ∉ r.moves (p.take i)) : transitionMass L i p e = 0 := by
  have zero : transitionMass L i p e = total L.paths (fun _ => 0) := by
    refine congrArg List.sum (List.map_congr_left ?_)
    intro y hy
    apply if_neg
    rintro ⟨eq,ye⟩
    exact he (eq ▸ h.step y hy i e ye)
  rw [zero,total_const,Nat.mul_zero]

theorem transition_pos_iff (hp : p ∈ (run K r).paths) (hi : i < K) :
    0 < transitionMass (run K r) i p e ↔ e ∈ r.moves (p.take i) := by
  constructor
  · intro h
    by_cases he : e ∈ r.moves (p.take i)
    · exact he
    rw [(run_spec K r).unavailable i p he] at h
    exact False.elim (Nat.lt_irrefl _ h)
  · intro he
    obtain ⟨y,hy,eq,ye⟩ := (next_support hp hi).mp he
    rw [transition_eq _ eq ye]
    exact prefix_positive (run_spec K r).pos _ _ hy

theorem transition_rule (hp : p ∈ (run K r).paths) (hi : i < K) (e : α) :
    total (r.moves (p.take i)) (r.score (p.take i)) * transitionMass (run K r) i p e =
    (if e ∈ r.moves (p.take i) then r.score (p.take i) e else 0) *
      prefixMass (run K r).paths (run K r).weight i p := by
  by_cases he : e ∈ r.moves (p.take i)
  · obtain ⟨y,hy,eq,ye⟩ := (next_support hp hi).mp he
    rw [if_pos he, transition_eq _ eq ye]
    have h := (run_spec K r).ratio y hy i e ye
    unfold prefixMass at h ⊢
    rw [eq] at h
    exact h
  · rw [if_neg he, (run_spec K r).unavailable i p he,Nat.mul_zero,Nat.zero_mul]

theorem Spec.forced_null (h : Spec K r L) (hp : p ∈ L.paths) (stop : p.length ≤ i) :
    prefixMass L.paths L.weight (i+1) p = prefixMass L.paths L.weight i p := by
  rw [prefix_step,prefixMass]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro y hy
  by_cases eq : y.take i = p.take i
  · have none : y.length ≤ i := by
      by_cases lt : i < y.length
      · have bad := h.step y hy i _ (List.getElem?_eq_getElem lt)
        rw [eq,List.take_of_length_le stop,
          h.stop p hp (Nat.lt_of_le_of_lt stop (Nat.lt_of_lt_of_le lt (h.len y hy)))] at bad
        contradiction
      omega
    rw [if_pos ⟨eq,(List.getElem?_eq_none none).trans (List.getElem?_eq_none stop).symm⟩,
        if_pos eq]
  · rw [if_neg (fun g => eq g.1),if_neg eq]

#print axioms transition_rule
#print axioms Spec.forced_null
end QueensWalk
