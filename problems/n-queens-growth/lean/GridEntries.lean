import GridOrbit

/-! # Construction of the sparse matrix and uniqueness of its cell indices -/

namespace QueensGrid
open QueensGeometry QueensOrient QueensPadding QueensGrowth

abbrev mass (k : Nat) (c : Int) := (ordered k c).length

def positions (c : Int) (p : Edge) := oct (2*p.1-c) (2*p.2-c)

def patch (k : Nat) (c : Int) (p : Edge) : Matrix :=
  (positions c p).map (fun x => (x,marginal k c (.inl p)))

def rings (k : Nat) (c : Int) : Matrix := (edges k).flatMap (patch k c)

def middle (D : Nat) (c : Int) : Matrix :=
  if c = 0 then [((0,0),D)] else []

def lifted (k : Nat) (c : Int) : Matrix := rings k c ++ middle (2*mass k c) c

variable {k : Nat} {c i : Int} {p q : Edge}

theorem positive_edge (hc : c=0 ∨ c=1) (hp : p ∈ edges k) :
    0 < 2*p.1-c ∧ 2*p.1-c < 2*p.2-c := by
  have h := mem_edges.mp hp
  unfold Valid at h
  omega

theorem axis_equiv (hc : c=0 ∨ c=1) :
    AxisN (orderNat k c) i ↔ Axis k c i := by
  have size : (orderNat k c : Int) = order k c := by unfold orderNat order; omega
  unfold AxisN Axis
  rw [size]

theorem rings_positions (k : Nat) (c : Int) :
    (rings k c).map Prod.fst = (edges k).flatMap (positions c) := by
  simp [rings,patch,List.map_flatMap,Function.comp_def]

theorem rings_disjoint (hc : c=0 ∨ c=1) (hp : p ∈ edges k) (hq : q ∈ edges k)
    {a : Cell} (ha : a ∈ positions c p) (hb : a ∈ positions c q) : p = q := by
  obtain ⟨u,v⟩ := positive_edge hc hp
  obtain ⟨w,z⟩ := positive_edge hc hq
  have h := oct_signature u v ha
  have g := oct_signature w z hb
  exact Prod.ext (by omega) (by omega)

theorem lifted_nodup (hc : c=0 ∨ c=1) (k : Nat) :
    ((lifted k c).map Prod.fst).Nodup := by
  rw [lifted,List.map_append,rings_positions]
  refine List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨u,v⟩ := positive_edge hc hp
    exact oct_nodup u v
  · exact (nd_edges k).imp_of_mem (fun {_ _} hp hq ne _ ha _ hb eq =>
      ne (rings_disjoint hc hp hq ha (eq.symm ▸ hb)))
  · unfold middle
    split <;> simp
  · intro x hx y hy eq
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨u,v⟩ := positive_edge hc hp
    have h := oct_signature u v hx
    unfold middle at hy
    split at hy
    · simp at hy
      rw [eq,hy] at h
      simp at h
      omega
    · contradiction

theorem lifted_inside (hc : c=0 ∨ c=1) {a : Cell × Nat} (ha : a ∈ lifted k c) :
    AxisN (orderNat k c) a.1.1 ∧ AxisN (orderNat k c) a.1.2 := by
  rw [axis_equiv hc,axis_equiv hc]
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨a,b,d,e,_⟩,_⟩ := mem_edges.mp hp
    have u := axis_mk hc a b
    have v := axis_mk hc d e
    exact oct_inside u (axis_neg u) v (axis_neg v) hx
  · unfold middle at h
    split at h
    · next e =>
      obtain rfl := List.mem_singleton.mp h
      have hz := (axis_zero_iff (k := k) hc).mpr e
      exact ⟨hz,hz⟩
    · contradiction

end QueensGrid
