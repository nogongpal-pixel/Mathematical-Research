import Represent

/-!
# Diagonal labels and completion by auxiliary vertices

The two summands of `AugEdge` represent a real edge and a pair
(dummy number, diagonal label). The dummy numbers run from 1 to 2k.
Canonical lists put the real edges first and then order auxiliary edges
by dummy number. The number of unused labels is exactly 2k.
-/

namespace QueensPadding
open QueensOrient QueensGeometry

abbrev AugEdge := Sum Edge (Int × Int)

def two (c : Int) (p : Edge) : List Int :=
  [((p.1-p.2).natAbs : Int), p.1+p.2-c]

def used (c : Int) (ps : List Edge) := ps.flatMap (two c)

def unused (k : Nat) (c : Int) (ps : List Edge) :=
  (indices (2*k)).filter (fun d => decide (d ∉ used c ps))

def pad (k : Nat) (ps : List Edge) (us : List Int) : List AugEdge :=
  ps.map Sum.inl ++ ((indices k).zip us).map Sum.inr

variable {k : Nat} {c d : Int} {p : Edge} {ps qs : List Edge} {us vs : List Int}

theorem mem_two : d ∈ two c p ↔ Label c p d := by simp [two, Label]

theorem mem_used : d ∈ used c ps ↔ ∃ p ∈ ps, Label c p d := by
  simp [used, mem_two]

theorem mem_unused : d ∈ unused k c ps ↔ d ∈ indices (2*k) ∧ d ∉ used c ps := by
  simp [unused]

theorem used_length (c : Int) (ps : List Edge) : (used c ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (((p.1-p.2).natAbs : Int) :: (p.1+p.2-c) :: used c ps).length = _
    simp only [List.length_cons, ih]
    omega

theorem used_nd (hc : c = 0 ∨ c = 1) (hp : ps ∈ pairings k c) : (used c ps).Nodup := by
  obtain ⟨_, all, ok⟩ := mem_pairings.mp hp
  refine List.pairwise_flatMap.mpr ⟨?_,ok.imp ?_⟩
  · intro a ha
    have hv := (all a ha).1
    apply List.nodup_cons.mpr
    refine ⟨?_, by simp⟩
    rw [List.mem_singleton]
    unfold Valid at hv
    omega
  · intro p q h x hx y hy e
    subst y
    exact h.2.2 x (mem_two.mp hx) (mem_two.mp hy)

theorem used_sub (hc : c = 0 ∨ c = 1) (hp : ps ∈ pairings k c) :
    ∀ d ∈ used c ps, d ∈ indices (2*k) := by
  intro d hd
  obtain ⟨a,ha,h⟩ := mem_used.mp hd
  have hv := ((mem_pairings.mp hp).2.1 a ha).1
  apply mem_indices.mpr
  unfold Valid at hv
  unfold Label at h
  omega

theorem unused_nd (k : Nat) (c : Int) (ps : List Edge) : (unused k c ps).Nodup :=
  (nd_indices (2*k)).filter _

theorem combined_nd (hc : c = 0 ∨ c = 1) (hp : ps ∈ pairings k c) :
    (used c ps ++ unused k c ps).Nodup :=
  List.pairwise_append.mpr ⟨used_nd hc hp,unused_nd k c ps,
    fun _ hx _ hy e => (mem_unused.mp hy).2 (e ▸ hx)⟩

theorem combined_iff (hc : c = 0 ∨ c = 1) (hp : ps ∈ pairings k c) :
    d ∈ used c ps ++ unused k c ps ↔ d ∈ indices (2*k) := by
  rw [List.mem_append, mem_unused]
  exact ⟨fun h => h.elim (used_sub hc hp d) And.left,
    fun h => (Classical.em (d ∈ used c ps)).imp id (And.intro h)⟩

theorem unused_length (hc : c = 0 ∨ c = 1) (hp : ps ∈ pairings k c) :
    (unused k c ps).length = 2*k := by
  have h := Nat.le_antisymm
    (size_bound (combined_nd hc hp) (fun _ h => (combined_iff hc hp).mp h))
    (size_bound (nd_indices (2*k)) (fun _ h => (combined_iff hc hp).mpr h))
  rw [List.length_append, used_length, (mem_pairings.mp hp).1, indices_length] at h
  omega

theorem mem_pad_real :
    Sum.inl p ∈ pad k ps us ↔ p ∈ ps := by simp [pad]

theorem mem_pad_aux :
    Sum.inr p ∈ pad k ps us ↔ p ∈ (indices k).zip us := by simp [pad]


private theorem zip_ext {xs : List Int} (nd : xs.Nodup)
    (hu : us.length = xs.length) (hv : vs.length = xs.length)
    (sub : ∀ z ∈ xs.zip us, z ∈ xs.zip vs) : us = vs := by
  induction xs generalizing us vs with
  | nil => simp_all
  | cons a xs ih =>
    cases us with
    | nil => simp at hu
    | cons u us =>
      cases vs with
      | nil => simp at hv
      | cons v vs =>
        obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
        have hvu : (a,u) ∈ (a,v) :: xs.zip vs := sub (a,u) (List.mem_cons_self)
        have eq : u = v := by
          rcases List.mem_cons.mp hvu with eq|hm
          · exact (Prod.mk.inj eq).2
          · exact False.elim (fresh (List.of_mem_zip hm).1)
        subst v
        simp only [List.length_cons, Nat.succ.injEq] at hu hv
        refine congrArg (List.cons u) (ih nd hu hv ?_)
        intro z hz
        have hm : z ∈ (a,u) :: xs.zip vs := sub z (List.mem_cons_of_mem (a,u) hz)
        exact (List.mem_cons.mp hm).resolve_left (fun e =>
          fresh (List.of_mem_zip (show (a,u) ∈ xs.zip us from e ▸ hz)).1)

theorem pad_ext (hp : ps ∈ pairings k c) (hq : qs ∈ pairings k c)
    (hu : us.length = 2*k) (hv : vs.length = 2*k)
    (same : ∀ z, z ∈ pad k ps us ↔ z ∈ pad k qs vs) : ps = qs ∧ us = vs :=
  ⟨repr_unique (pairing_subset hp) (pairing_subset hq)
    (fun p => mem_pad_real.symm.trans ((same (Sum.inl p)).trans mem_pad_real)),
   zip_ext (nd_indices k) (hu.trans (indices_length k).symm)
    (hv.trans (indices_length k).symm)
    (fun _ h => mem_pad_aux.mp ((same _).mp (mem_pad_aux.mpr h)))⟩

theorem pad_nd (hp : ps ∈ pairings k c) (hu : us.length = 2*k) :
    (pad k ps us).Nodup := by
  have pp : ps.Nodup := (mem_pairings.mp hp).2.2.imp
    (fun {p q} h e => by subst q; exact Int.lt_irrefl _ h.1)
  have nz : (((indices k).zip us).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by simp [indices_length, hu])]
    exact nd_indices k
  refine List.pairwise_append.mpr
    ⟨List.pairwise_map.mpr (pp.imp (fun {_ _} h e => h (Sum.inl.inj e))),
    List.pairwise_map.mpr ((List.pairwise_map.mp nz).imp
      (fun {_ _} h e => h (congrArg Prod.fst (Sum.inr.inj e)))),?_⟩
  intro x hx y hy h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  contradiction

theorem pad_length (hp : ps ∈ pairings k c) (hu : us.length = 2*k) :
    (pad k ps us).length = 3*k := by
  simp only [pad,List.length_append,List.length_map,List.length_zip,
    indices_length, hu, (mem_pairings.mp hp).1]
  omega

end QueensPadding
