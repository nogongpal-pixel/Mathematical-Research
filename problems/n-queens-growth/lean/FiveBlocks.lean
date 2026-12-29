import BlockList

/-! # The five-block counting inequality

For every common profile H and every b in [n/2, 3n/5], appending the
five independently chosen blocks multiplies the count of simultaneously
admissible bounded pairings by at least |H|^5.
-/

namespace QueensBlocks
open QueensGeometry QueensOrient

variable {b n : Nat} {H : List (Micro n)}

theorem letters_mem {α : Type} {alphabet : List α} {m : Nat}
    {f : Fin m → α} (h : f ∈ words alphabet m) : ∀ i, f i ∈ alphabet := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    rw [words] at h
    obtain ⟨a,ha,r⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp r
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact ih hg j

def extensions (b : Nat) (H : List (Micro n)) : List (List Cell) :=
  (capped b).flatMap fun ps => (words H 5).map fun F => ps ++ blockList b F

theorem extensions_length (b : Nat) (H : List (Micro n)) :
    (extensions b H).length = Bcap b * H.length ^ 5 := by
  unfold extensions Bcap
  rw [QueensPerm.flat_length _ (n := H.length ^ 5)
    (fun _ _ => by rw [List.length_map,words_length]),Nat.mul_comm]

theorem extensions_nd (b : Nat) (prof : Profile n H) : (extensions b H).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, (capped_nd b).imp_of_mem ?_⟩
  · intro ps _
    apply List.pairwise_map.mpr
    exact (words_nd prof.nd 5).imp (fun {_ _} ne he =>
      ne (block_inj (List.append_cancel_left he)))
  · intro ps qs hp hq ne x hx y hy eq
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨G,_,rfl⟩ := List.mem_map.mp hy
    have lp := (mem_pairings.mp (capped_mem.mp hp).1).1
    have lq := (mem_pairings.mp (capped_mem.mp hq).1).1
    exact ne (List.append_inj_left eq (lp.trans lq.symm))

theorem extensions_subset (hlo : n ≤ 2*b) (hhi : 5*b ≤ 3*n) (prof : Profile n H) :
    extensions b H ⊆ capped (b + 5*n) := by
  intro xs h
  obtain ⟨ps,hp,r⟩ := List.mem_flatMap.mp h
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp r
  exact block_append hlo hhi prof (letters_mem hF) hp

/-- The recurrence itself works even for b < 4. The range b ≥ 4 guarantees
that Bcap b is positive by Bcap_pos. -/
theorem five_blocks (_hb : 4 ≤ b) (hlo : n ≤ 2*b) (hhi : 5*b ≤ 3*n)
    (prof : Profile n H) : Bcap b * H.length ^ 5 ≤ Bcap (b + 5*n) := by
  rw [← extensions_length]
  exact QueensCompletion.nodup_bound (extensions_nd b prof) (extensions_subset hlo hhi prof)

#print axioms five_blocks

end QueensBlocks
