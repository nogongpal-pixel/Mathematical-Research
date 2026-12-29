import OrientDefs
import Labels

/-! Free indices and the full cardinality criterion for the deterministic
completion of a partial matching. -/

namespace QueensCompletion
open QueensGeometry QueensOrient

variable {k : Nat} {c a b : Int} {M : List Cell} {p q : Cell}

structure Pack (k : Nat) (c : Int) (M : List Cell) : Prop where
  bounds : ∀ p ∈ M, Valid k p
  apart : M.Pairwise (Apart c)

abbrev InRange (k : Nat) (i : Int) : Prop := 1 ≤ i ∧ i ≤ 2*(k : Int)

abbrev Free (M : List Cell) (a : Int) : Prop :=
  ∀ p ∈ M, ¬ Primary p a

abbrev Unused (c : Int) (M : List Cell) (d : Int) : Prop :=
  ∀ p ∈ M, ¬ Label c p d

abbrev indices (M : List Cell) : List Int :=
  M.flatMap fun p => [p.1,p.2]

theorem mem_indices : a ∈ indices M ↔ ∃ e ∈ M, Primary e a := by
  simp [indices, Primary]

theorem length_indices : (indices M).length = 2 * M.length := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    change (p.1 :: p.2 :: indices M).length = _
    simp only [List.length_cons, ih]
    omega

theorem pack_nodup (hm : Pack k c M) : (indices M).Nodup := by
  induction M with
  | nil => exact List.nodup_nil
  | cons p M ih =>
    obtain ⟨ha,hpw⟩ := List.pairwise_cons.mp hm.apart
    have tail := ih ⟨fun e h => hm.bounds e (List.mem_cons_of_mem p h), hpw⟩
    have fresh : ∀ z, Primary p z → z ∉ indices M := by
      intro z hz h
      obtain ⟨q,hq,hz'⟩ := mem_indices.mp h
      exact (ha q hq).1 z hz hz'
    have hp := hm.bounds p (by simp)
    change (p.1 :: p.2 :: indices M).Nodup
    exact List.nodup_cons.mpr
      ⟨fun h => (List.mem_cons.mp h).elim hp.2.2.2.2 (fresh _ (.inl rfl)),
       List.nodup_cons.mpr ⟨fresh _ (.inr rfl), tail⟩⟩

theorem apart_swap (h : Apart c p q) : Apart c q p :=
  ⟨fun i a b => h.1 i b a, fun d a b => h.2 d b a⟩

theorem edges_apart (h : M.Pairwise (Apart c)) (hp : p ∈ M) (hq : q ∈ M)
    (ne : p ≠ q) : Apart c p q := by
  induction M with
  | nil => contradiction
  | cons u M ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with hpu|hp
    · subst p
      exact ha q ((List.mem_cons.mp hq).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp hq with hqu|hq
    · subst q
      exact apart_swap (ha p hp)
    exact ih ht hp hq

theorem nodup_bound {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have tail : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro eq
        exact fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem x hy))
    have le := ih nd' tail
    have pos : 0 < ys.length := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at le
    rw [List.length_cons]
    omega

private def pool (k : Nat) := (List.range (2*k)).map fun (i : Nat) => (i : Int)+1

private theorem pool_mem : a ∈ pool k ↔ InRange k a := by
  simp only [pool, List.mem_map, List.mem_range, InRange]
  constructor
  · rintro ⟨i,hi,h⟩
    omega
  · intro h
    exact ⟨(a-1).toNat,by omega,by omega⟩

private theorem pool_nd : (pool k).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp (by
    intro a b h
    change (a : Int)+1 ≠ (b : Int)+1
    omega))

private theorem pool_length : (pool k).length = 2*k := by
  simp [pool]


private theorem missing {xs : List Int} (small : xs.length < 2*k) :
    ∃ a, InRange k a ∧ a ∉ xs := by
  apply Classical.byContradiction
  intro neg
  have le := nodup_bound (xs := pool k) (ys := xs) pool_nd (by
    intro x hx
    exact Classical.byContradiction fun h => neg ⟨x,pool_mem.mp hx,h⟩)
  rw [pool_length] at le
  omega

private theorem free_of_missing (h : a ∉ indices M) : Free M a :=
  fun e he ha => h (mem_indices.mpr ⟨e,he,ha⟩)

theorem free_pair (small : M.length < k) :
    ∃ a b, InRange k a ∧ InRange k b ∧ a ≠ b ∧ Free M a ∧ Free M b := by
  obtain ⟨a,ha,h⟩ := missing (k := k) (xs := indices M) (by rw [length_indices]; omega)
  obtain ⟨b,hb,h'⟩ := missing (k := k) (xs := a :: indices M)
    (by rw [List.length_cons, length_indices]; omega)
  exact ⟨a,b,ha,hb,fun eq => h' (List.mem_cons.mpr (.inl eq.symm)),free_of_missing h,
    free_of_missing fun h0 => h' (List.mem_cons_of_mem a h0)⟩

theorem full (hm : Pack k c M) (size : M.length = k) :
    Matching k c (fun p => p ∈ M) := by
  refine ⟨hm.bounds, ?_, ?_, ?_⟩
  · intro i hi lo
    apply mem_indices.mp
    apply Classical.byContradiction
    intro hmiss
    have nd := List.nodup_cons.mpr ⟨hmiss,pack_nodup hm⟩
    have le := nodup_bound (ys := pool k) nd (by
      intro j hj
      apply pool_mem.mpr
      rcases List.mem_cons.mp hj with hji|hj
      · subst j
        exact ⟨hi,lo⟩
      obtain ⟨p,hp,hj⟩ := mem_indices.mp hj
      have h := hm.bounds p hp
      unfold Primary at hj
      unfold Valid at h
      unfold InRange
      omega)
    rw [pool_length,List.length_cons,length_indices] at le
    omega
  · intro p q hp hq i hi hj
    exact Classical.byContradiction fun ne => (edges_apart hm.apart hp hq ne).1 i hi hj
  · intro p q hp hq d hi hj
    exact Classical.byContradiction fun ne => (edges_apart hm.apart hp hq ne).2 d hi hj

theorem pack_unique (hm : Pack k c M) : M.Nodup := by
  apply hm.apart.imp
  intro p q h he
  subst q
  exact h.1 p.1 (.inl rfl) (.inl rfl)

end QueensCompletion
