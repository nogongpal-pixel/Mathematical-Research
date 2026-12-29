import Padding

/-! Canonical completions and their exposures are perfect matchings of the
augmented hypergraph. Each of the three vertex classes is covered exactly
once, witnessed by an explicit list permutation. -/
namespace QueensPadding
open QueensOrient QueensGeometry

def Allowed (k : Nat) : AugEdge → Prop
  | .inl p => p ∈ edges k
  | .inr p => p.1 ∈ indices k ∧ p.2 ∈ indices (2*k)

def primaries : AugEdge → List Int
  | .inl p => [p.1,p.2]
  | .inr _ => []

def dummies : AugEdge → List Int
  | .inl _ => []
  | .inr p => [p.1]

def labels (c : Int) : AugEdge → List Int
  | .inl p => two c p
  | .inr p => [p.2]

structure Perfect (k : Nat) (c : Int) (xs : List AugEdge) : Prop where
  allowed : ∀ e ∈ xs, Allowed k e
  prim : (xs.flatMap primaries).Perm (indices k)
  aux : (xs.flatMap dummies).Perm (indices k)
  diag : (xs.flatMap (labels c)).Perm (indices (2*k))

private theorem perm_of_mem {xs ys : List Int} (h : xs.Nodup) (g : ys.Nodup)
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .refl _
    | cons y ys => exact False.elim (List.not_mem_nil ((same y).mpr List.mem_cons_self))
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    refine List.cons_perm_iff_perm_erase.mpr
      ⟨(same x).mp List.mem_cons_self, ih nd (g.erase x) ?_⟩
    intro i
    by_cases e : i = x
    · subst i
      exact iff_of_false fresh g.not_mem_erase
    rw [List.mem_erase_of_ne e, ← same i, List.mem_cons, or_iff_right e]

private theorem flat_empty {α β : Type} (xs : List α) :
    xs.flatMap (fun _ => ([] : List β)) = [] := by
  induction xs <;> simp_all

private theorem flat_single {α β : Type} (xs : List α) (f : α → β) :
    xs.flatMap (fun a => [f a]) = xs.map f := by
  induction xs <;> simp_all

variable {k : Nat} {c : Int} {xs ys : List AugEdge}

theorem padded_perfect (hc : c = 0 ∨ c = 1) (hx : xs ∈ padded k c) :
    Perfect k c xs := by
  obtain ⟨ps,hp,hy⟩ := mem_padded.mp hx
  obtain ⟨us,hu,rfl⟩ := mem_completions.mp hy
  have hl := hu.length_eq.trans ((unused_length hc hp).trans (indices_length k).symm)
  have hmatch := matched (pairing_subset hp)
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    cases e with
    | inl p => exact mem_edges.mpr ((mem_pairings.mp hp).2.1 p (mem_pad_real.mp he))
    | inr p =>
      obtain ⟨i,d⟩ := p
      have hm := List.of_mem_zip (mem_pad_aux.mp he)
      exact ⟨hm.1, (mem_unused.mp (hu.mem_iff.mp hm.2)).1⟩
  · simp only [pad,List.flatMap_append,List.flatMap_map,primaries,flat_empty,
      List.append_nil]
    refine perm_of_mem (ends_nodup hmatch.bounds (mem_pairings.mp hp).2.2)
      (nd_indices k) (fun i => ⟨ends_sub hmatch.bounds i, ?_⟩)
    intro hi
    obtain ⟨lo,up⟩ := mem_indices.mp hi
    exact mem_ends.mpr (hmatch.cover i lo up)
  · simp only [pad,List.flatMap_append,List.flatMap_map,dummies,flat_empty,
      List.nil_append,flat_single]
    exact .of_eq (List.map_fst_zip (Nat.le_of_eq hl.symm))
  · simp only [pad,List.flatMap_append,List.flatMap_map,labels,flat_single]
    rw [List.map_snd_zip (Nat.le_of_eq hl)]
    exact (hu.append_left (used c ps)).trans
      (perm_of_mem (combined_nd hc hp) (nd_indices (2*k)) (fun _ => combined_iff hc hp))

theorem ordered_perfect (hc : c = 0 ∨ c = 1) (hy : ys ∈ ordered k c) :
    Perfect k c ys := by
  obtain ⟨xs,hx,h⟩ := mem_ordered.mp hy
  have hx' := padded_perfect hc hx
  exact ⟨fun e he => hx'.allowed _ (h.mem_iff.mp he),
    (h.flatMap_right primaries).trans hx'.prim, (h.flatMap_right dummies).trans hx'.aux,
    (h.flatMap_right (labels c)).trans hx'.diag⟩

#print axioms ordered_perfect

end QueensPadding
