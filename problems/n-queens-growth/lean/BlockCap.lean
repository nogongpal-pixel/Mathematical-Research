import Count

/-! A canonical list of bounded simultaneous pairings. -/

namespace QueensBlocks
open QueensGeometry QueensOrient QueensGrowth

def capped (k : Nat) : List (List Cell) :=
  (pairings k 0).filter (fun xs => decide (xs ∈ pairings k 1 ∧
    ∀ p ∈ xs, p.1 + p.2 ≤ (Queens.cap k : Int)))

def Bcap (k : Nat) : Nat := (capped k).length

theorem capped_mem {k : Nat} {xs : List Cell} :
    xs ∈ capped k ↔ xs ∈ pairings k 0 ∧ xs ∈ pairings k 1 ∧
      ∀ p ∈ xs, p.1 + p.2 ≤ (Queens.cap k : Int) := by
  simp only [capped,List.mem_filter,decide_eq_true_eq]

theorem capped_nd (k : Nat) : (capped k).Nodup := (nd_pairings k 0).filter _

theorem Bcap_le (k : Nat) {c : Int} (hc : c = 0 ∨ c = 1) : Bcap k ≤ B k c := by
  refine QueensCompletion.nodup_bound (ys := pairings k c) (capped_nd k) ?_
  intro xs hx
  rcases hc with rfl|rfl
  · exact (capped_mem.mp hx).1
  exact (capped_mem.mp hx).2.1

theorem Bcap_pos {k : Nat} (hk : 4 ≤ k) : 0 < Bcap k := by
  obtain ⟨ps,len,all,pw⟩ := Queens.universal_matching k hk
  have good (c : Int) (par : c = 0 ∨ c = 1) : QueensCompletion.Pack k c (ps.map liftPair) := by
    constructor
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact lift_valid (all q hq).1
    · exact List.pairwise_map.mpr (pw.imp_of_mem (fun {p q} hp hq cp =>
        lift_apart par (all p hp).1 (all q hq).1 cp))
  obtain ⟨xs,hxs,mem⟩ := exists_repr
    (QueensCompletion.full (good 0 (.inl rfl)) (by simp [len]))
  obtain ⟨size,bounds,order⟩ := mem_placements.mp hxs
  have data : ∀ p ∈ xs, p.1 < p.2 ∧ p.1 + p.2 ≤ (Queens.cap k : Int) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((mem p).mp hp)
    have g := all q hq
    unfold Queens.Valid at g
    simp only [liftPair]
    omega
  have v := fun p hp => And.intro (bounds p hp) (data p hp).1
  have order' : xs.Pairwise (Before 1) := by
    apply order.imp_of_mem
    intro p q hp hq h
    have ne : p ≠ q := fun e => (Int.lt_irrefl _) (e ▸ h.1)
    exact ⟨h.1, QueensCompletion.edges_apart (good 1 (.inr rfl)).apart
      ((mem p).mp hp) ((mem q).mp hq) ne⟩
  have yes : xs ∈ capped k :=
    capped_mem.mpr ⟨mem_pairings.mpr ⟨size,v,order⟩,mem_pairings.mpr ⟨size,v,order'⟩,
      fun p hp => (data p hp).2⟩
  exact List.length_pos_of_mem yes

#print axioms Bcap_pos

end QueensBlocks
