import PaddingBase
import Permutations

/-!
# Exact sample spaces for the upper bound

Each pairing admits (2k)! assignments of its unused labels to the
distinguishable auxiliary vertices. Exposing the 3k real and auxiliary
edges of each completion in any order contributes a further (3k)!.
The canonical lists, their completions, and the ordered histories are
all duplicate-free.
-/

namespace QueensPadding
open QueensGeometry QueensOrient QueensPerm

def completions (k : Nat) (c : Int) (ps : List Edge) : List (List AugEdge) :=
  (permute (unused k c ps)).map (pad k ps)

def padded (k : Nat) (c : Int) : List (List AugEdge) :=
  (pairings k c).flatMap (completions k c)

def ordered (k : Nat) (c : Int) : List (List AugEdge) :=
  (padded k c).flatMap permute

variable {k : Nat} {c : Int} {ps qs : List Edge} {xs ys : List AugEdge}

theorem mem_completions :
    xs ∈ completions k c ps ↔ ∃ us, us.Perm (unused k c ps) ∧ pad k ps us = xs := by
  simp [completions, mem_permute]

theorem mem_padded :
    xs ∈ padded k c ↔ ∃ ps ∈ pairings k c, xs ∈ completions k c ps :=
  List.mem_flatMap

theorem mem_ordered :
    ys ∈ ordered k c ↔ ∃ xs ∈ padded k c, ys.Perm xs := by
  simp only [ordered, List.mem_flatMap, mem_permute]

theorem length_completions (hc : c = 0 ∨ c = 1) (hp : ps ∈ pairings k c) :
    (completions k c ps).length = fact (2*k) := by
  simp only [completions,List.length_map,length_permute,unused_length hc hp]

theorem nd_completions (hc : c = 0 ∨ c = 1) (hp : ps ∈ pairings k c) :
    (completions k c ps).Nodup := by
  refine List.pairwise_map.mpr ((nd_permute (unused_nd k c ps)).imp_of_mem ?_)
  intro us vs hu hv ne eq
  exact ne (pad_ext hp hp ((mem_permute.mp hu).length_eq.trans (unused_length hc hp))
    ((mem_permute.mp hv).length_eq.trans (unused_length hc hp))
    (fun _ => by rw [eq])).2

theorem length_padded (k : Nat) (hc : c = 0 ∨ c = 1) :
    (padded k c).length = (pairings k c).length * fact (2*k) := by
  rw [Nat.mul_comm]
  exact flat_length (completions k c) (fun _ hp => length_completions hc hp)

theorem perm_completions (hc : c = 0 ∨ c = 1) (hp : ps ∈ pairings k c)
    (hq : qs ∈ pairings k c) (hx : xs ∈ completions k c ps)
    (hy : ys ∈ completions k c qs) (perm : xs.Perm ys) : ps = qs ∧ xs = ys := by
  obtain ⟨us,hu,rfl⟩ := mem_completions.mp hx
  obtain ⟨vs,hv,rfl⟩ := mem_completions.mp hy
  obtain ⟨rfl,rfl⟩ := pad_ext hp hq (hu.length_eq.trans (unused_length hc hp))
    (hv.length_eq.trans (unused_length hc hq)) (fun _ => perm.mem_iff)
  exact ⟨rfl,rfl⟩

theorem nd_padded (k : Nat) (hc : c = 0 ∨ c = 1) : (padded k c).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ h => nd_completions hc h,
    (nd_pairings k c).imp_of_mem ?_⟩
  intro ps qs hp hq ne x hx y hy eq
  subst y
  exact ne (perm_completions hc hp hq hx hy (.refl x)).1

theorem padded_properties (hc : c = 0 ∨ c = 1) (hx : xs ∈ padded k c) :
    xs.Nodup ∧ xs.length = 3*k := by
  obtain ⟨ps,hp,hy⟩ := mem_padded.mp hx
  obtain ⟨us,hu,rfl⟩ := mem_completions.mp hy
  have eq := hu.length_eq.trans (unused_length hc hp)
  exact ⟨pad_nd hp eq, pad_length hp eq⟩

theorem length_ordered (k : Nat) (hc : c = 0 ∨ c = 1) :
    (ordered k c).length = (pairings k c).length * fact (2*k) * fact (3*k) := by
  rw [← length_padded k hc, Nat.mul_comm]
  exact flat_length permute (fun xs hx =>
    (length_permute xs).trans (congrArg fact (padded_properties hc hx).2))

theorem nd_ordered (k : Nat) (hc : c = 0 ∨ c = 1) : (ordered k c).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ h => nd_permute (padded_properties hc h).1,
    (nd_padded k hc).imp_of_mem ?_⟩
  intro xs ys hxs hys ne x hx y hy eq
  subst y
  obtain ⟨ps,hp,hm⟩ := mem_padded.mp hxs
  obtain ⟨qs,hq,hn⟩ := mem_padded.mp hys
  exact ne (perm_completions hc hp hq hm hn
    ((mem_permute.mp hx).symm.trans (mem_permute.mp hy))).2

theorem ordered_properties (hc : c = 0 ∨ c = 1) (hy : ys ∈ ordered k c) :
    ys.Nodup ∧ ys.length = 3*k := by
  obtain ⟨xs,hx,h⟩ := mem_ordered.mp hy
  have props := padded_properties hc hx
  exact ⟨h.symm.nodup props.1,h.length_eq.trans props.2⟩

#print axioms nd_ordered
#print axioms length_ordered

end QueensPadding
