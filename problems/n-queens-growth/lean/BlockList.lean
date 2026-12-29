import BlockPairs
import ToroidalBase

/-! Concatenating all five blocks gives a larger canonical list in the same
bounded family. Its restriction to the new vertices determines the five
choices uniquely. -/

namespace QueensBlocks
open QueensGeometry QueensOrient

variable {b n : Nat} {H : List (Micro n)} {c : Int}

private theorem ordered_fin (m : Nat) : (List.finRange m).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_finRange, List.getElem_finRange]
  exact lt

def blockList (b : Nat) (F : Choice n) : List Cell :=
  (List.finRange 5).flatMap fun a => (List.finRange n).map (blockEdge b a (F a))

theorem block_length (b : Nat) (F : Choice n) : (blockList b F).length = 5*n := by
  unfold blockList
  rw [QueensPerm.flat_length _ (n := n) (fun _ _ => by simp)]
  rw [List.length_finRange, Nat.mul_comm]

theorem block_mem {F : Choice n} {p : Cell} :
    p ∈ blockList b F ↔ ∃ a x, blockEdge b a (F a) x = p := by
  simp only [blockList, List.mem_flatMap, List.mem_map, all_fin, true_and]

theorem block_inj {F G : Choice n} (he : blockList b F = blockList b G) : F = G := by
  funext a x
  have mem : blockEdge b a (F a) x ∈ blockList b G := he ▸ block_mem.mpr ⟨a,x,rfl⟩
  obtain ⟨z,y,eq⟩ := block_mem.mp mem
  exact block_recover eq.symm

theorem block_window {F : Choice n} {p : Cell} (h : p ∈ blockList b F) : Window b n p := by
  obtain ⟨a,x,rfl⟩ := block_mem.mp h
  exact edge_window _ _ _ _

theorem block_order (b : Nat) (hlo : n ≤ 2*b) (hc : c = 0 ∨ c = 1)
    (prof : Profile n H) {F : Choice n} (ok : ∀ a, F a ∈ H) :
    (blockList b F).Pairwise (Before c) := by
  refine List.pairwise_flatMap.mpr ⟨?_, (ordered_fin 5).imp ?_⟩
  · intro a _
    exact List.pairwise_map.mpr ((ordered_fin n).imp fun {_ _} lt =>
      block_before b hlo hc prof F ok (.inr ⟨rfl,lt⟩))
  · intro a z lt p hp q hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
    exact block_before b hlo hc prof F ok (.inl lt)

theorem block_append (hlo : n ≤ 2*b) (hhi : 5*b ≤ 3*n)
    (prof : Profile n H) {F : Choice n} (ok : ∀ a, F a ∈ H)
    {ps : List Cell} (hp : ps ∈ capped b) :
    ps ++ blockList b F ∈ capped (b + 5*n) := by
  obtain ⟨even,odd,cap⟩ := capped_mem.mp hp
  have lift (c : Int) (hc : c = 0 ∨ c = 1) (old : ps ∈ pairings b c) :
      ps ++ blockList b F ∈ pairings (b + 5*n) c := by
    obtain ⟨len,v,before⟩ := mem_pairings.mp old
    refine mem_pairings.mpr ⟨by rw [List.length_append, len, block_length],
      List.forall_mem_append.mpr ⟨?_,fun _ h => (block_window h).valid⟩,
      List.pairwise_append.mpr ⟨before,block_order b hlo hc prof ok,?_⟩⟩
    · intro p h
      obtain ⟨val,lt⟩ := v p h
      refine ⟨?_,lt⟩
      unfold Valid at *
      omega
    · exact fun p h _ h' => before_window hhi hc (v p h).1 (cap p h) (block_window h')
  refine capped_mem.mpr ⟨lift 0 (.inl rfl) even,lift 1 (.inr rfl) odd,
    List.forall_mem_append.mpr ⟨?_,fun _ h => (block_window h).cap hhi⟩⟩
  intro p h
  have := cap p h
  unfold Queens.cap at *
  omega

end QueensBlocks
