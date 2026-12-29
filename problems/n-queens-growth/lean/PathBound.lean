import Completion
import Orient
import Permutations

/-!
# Counting ordered partial paths that admit deterministic completion

Each good ordered matching is recovered from a canonical full matching,
a bounded script with six coordinates per switch, and an ordering of T
recovered edges. Canonicalizing the full matching avoids charging an
extraneous orientation factor.
-/

namespace QueensCompletion
open QueensGeometry QueensOrient QueensPerm
variable {k T r : Nat} {c : Int} {M N : List Cell}

private theorem normalize_end (hm : Pack k c M) (len : M.length = k) :
    ∃ F ∈ pairings k c, (M.map canon).Perm F := by
  let le := fun p q => decide (key p ≤ key q)
  let P := M.mergeSort le
  have hperm : P.Perm M := List.mergeSort_perm M le
  have sorted : P.Pairwise (fun p q => le p q = true) := by
    refine List.sorted_mergeSort ?_ ?_ M
    · intro p q u
      simp only [le,decide_eq_true_eq]
      omega
    intro p q
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    omega
  have sep := hperm.symm.pairwise hm.apart apart_swap
  have order : P.Pairwise (Before c) := by
    apply (sorted.and sep).imp
    intro p q h
    have hle := of_decide_eq_true h.1
    refine ⟨?_, h.2⟩
    have key_mem (t : Cell) : Primary t (key t) := by unfold Primary key; omega
    have ne : key p ≠ key q := by
      intro e
      exact h.2.1 (key p) (key_mem p) (e.symm ▸ key_mem q)
    omega
  exact ⟨P.map canon,normal_iff.mp (mem_placements.mpr ⟨hperm.length_eq.trans len,
    fun p hp => hm.bounds p (hperm.subset hp),order⟩), hperm.symm.map canon⟩

private theorem normalize_step {p t : Cell} {a b : Int} {s : List Entry}
    (hp : p ∈ M) (later : ((replaceOne M a b p t).map canon).Perm (recover N s)) :
    (M.map canon).Perm (recover N ((canon p,canon (a,t.1),canon (b,t.2))::s)) := by
  have h := (later.erase (canon (a,t.1))).erase (canon (b,t.2))
  simp only [replaceOne, List.map_cons, List.erase_cons_head] at h
  rw [cell_erase,cell_erase] at h
  have h' := List.perm_cons_erase hp
  rw [cell_erase] at h'
  exact (h'.map canon).trans (h.cons (canon p))

theorem canonical_script (par : c = 0 ∨ c = 1) (hm : Pack k c M)
    (deficit : M.length + r = k) (rich : Rich k c M) :
    ∃ F ∈ pairings k c, ∃ s : List Entry, s.length = r ∧
        (∀ e ∈ s, Bounded k e) ∧ (M.map canon).Perm (recover F s) := by
  induction r generalizing M with
  | zero =>
    obtain ⟨F,hF,hperm⟩ := normalize_end hm (by omega)
    exact ⟨F,hF,[],rfl,by simp,hperm⟩
  | succ r ih =>
    have small : M.length < k := by omega
    obtain ⟨a,b,ha,hb,ne,fa,fb⟩ := free_pair small
    obtain ⟨C,hc,large⟩ := rich a b ha hb ne fa fb
    obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (show 0 < C.length by omega)
    have cand := hc.valid t ht
    obtain ⟨p,hp,rot⟩ := cand.selected
    have pack := pack_step hm ha hb ne fa fb cand hp rot
    have good := rich_step par hm rich small hp rot a b
    have def' : (replaceOne M a b p t).length + r = k := by rw [step_size hp]; omega
    obtain ⟨F,hF,s,ls,ok,undo⟩ := ih pack def' good
    refine ⟨F,hF,(canon p,canon (a,t.1),canon (b,t.2))::s,
      by simp [ls],?_,normalize_step hp undo⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨(valid_canon.mpr (hm.bounds p hp)).1,
        (valid_canon.mpr (pack.bounds _ (by simp [replaceOne]))).1,
        (valid_canon.mpr (pack.bounds _ (by simp [replaceOne]))).1⟩
    exact ok e he

private def triples (k : Nat) : List Entry :=
  (grid k).flatMap fun x => (grid k).flatMap fun y => (grid k).map fun z => (x,y,z)

private def scripts (k : Nat) : Nat → List (List Entry)
  | 0 => [[]]
  | r+1 => (triples k).flatMap fun e => (scripts k r).map (List.cons e)

private theorem grid_size (k : Nat) : (grid k).length = (2*k)^2 := by
  have len : (QueensOrient.indices k).length = 2*k := by simp [QueensOrient.indices]
  unfold grid
  rw [flat_length _ (n := 2*k) (by intros; rw [List.length_map, len]),len, Nat.pow_two]

private theorem triples_size (k : Nat) : (triples k).length = (2*k)^6 := by
  unfold triples
  rw [flat_length _ (n := (2*k)^2 * (2*k)^2) (by
    intro x _
    rw [flat_length _ (n := (2*k)^2) (by intros; rw [List.length_map,grid_size]),grid_size]),
    grid_size]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]

private theorem scripts_size (k r : Nat) : (scripts k r).length = (2*k)^(6*r) := by
  induction r with
  | zero => simp [scripts]
  | succ r ih =>
    rw [scripts,flat_length _ (n := (2*k)^(6*r)) (by intros; rw [List.length_map,ih]),
      triples_size, Nat.mul_succ, Nat.pow_add]

private theorem script_mem {s : List Entry} (len : s.length = r) (ok : ∀ e ∈ s, Bounded k e) :
    s ∈ scripts k r := by
  have in_grid (p : Cell) (v : Valid k p) : p ∈ grid k :=
    mem_grid.mpr ⟨QueensOrient.mem_indices.mpr ⟨v.1,v.2.1⟩,
      QueensOrient.mem_indices.mpr ⟨v.2.2.1,v.2.2.2.1⟩⟩
  subst r
  induction s with
  | nil => simp [scripts]
  | cons e s ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp ok
    have he : e ∈ triples k := List.mem_flatMap.mpr ⟨_,in_grid _ h.1,
      List.mem_flatMap.mpr ⟨_,in_grid _ h.2.1,List.mem_map.mpr ⟨_,in_grid _ h.2.2,rfl⟩⟩⟩
    exact List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨s,ih hs,rfl⟩⟩

private def outputs (T : Nat) (N : List Cell) (s : List Entry) : List (List Cell) :=
  if (recover N s).length = T then permute (recover N s) else []

private def allOutputs (k T r : Nat) (c : Int) : List (List Cell) :=
  (pairings k c).flatMap (fun N => (scripts k r).flatMap (outputs T N))

private theorem flat_le {α β : Type} (f : α → List β) {xs : List α} {n : Nat}
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih ht) hx

private theorem allOutputs_le (k T r : Nat) (c : Int) :
    (allOutputs k T r c).length ≤ (pairings k c).length * (2*k)^(6*r) * fact T := by
  rw [Nat.mul_assoc]
  refine flat_le _ ?_
  intro N _
  rw [← scripts_size k r]
  refine flat_le _ ?_
  intro s _
  unfold outputs
  split
  · rename_i h
    simp only [length_permute,h,Nat.le_refl]
  exact Nat.zero_le _

private theorem output_mem (par : c = 0 ∨ c = 1) (len : T + r = k) (size : M.length = T)
    (hm : Pack k c M) (rich : Rich k c M) (asc : ∀ e ∈ M, e.1 < e.2) :
    M ∈ allOutputs k T r c := by
  obtain ⟨N,hN,s,ls,bs,perm⟩ := canonical_script par hm (r:=r) (size ▸ len) rich
  have iden : M.map canon = M := by
    have eq : ∀ p ∈ M, canon p = id p := by
      intro p hp
      have lt := asc p hp
      simp only [canon,key,id_eq,Prod.ext_iff]
      omega
    exact (List.map_congr_left eq).trans (List.map_id M)
  rw [iden] at perm
  have eq := perm.length_eq.symm.trans size
  refine List.mem_flatMap.mpr ⟨N,hN,List.mem_flatMap.mpr ⟨s,script_mem ls bs,?_⟩⟩
  rw [outputs, if_pos eq, mem_permute]
  exact perm

/-- The T! factor accounts only for the order of choices. Each of r switches
    needs at most six distance indices. -/
theorem path_bound {k T r : Nat} {c : Int} {paths : List (List Cell)}
    (par : c = 0 ∨ c = 1) (len : T + r = k) (nd : paths.Nodup)
    (ok : ∀ M ∈ paths, M.length = T ∧ Pack k c M ∧ Rich k c M ∧
      ∀ e ∈ M, e.1 < e.2) :
    paths.length ≤ (pairings k c).length * (2*k)^(6*r) * QueensPerm.fact T := by
  refine Nat.le_trans (nodup_bound nd ?_) (allOutputs_le k T r c)
  intro M hM
  obtain ⟨size,hm,rich,asc⟩ := ok M hM
  exact output_mem par len size hm rich asc

#print axioms canonical_script
#print axioms path_bound

end QueensCompletion
