import OrientDefs

/-!
# The orientation factor for quarter-turn queens

All lists are finite, executable and duplicate-free. Unoriented matchings
use the smaller endpoint first. In either orientation, edges are ordered by
their smaller endpoint, so permuting the orbits does not add a factor k!.
-/
namespace QueensOrient
open QueensGeometry

abbrev key (p : Edge) : Int := min p.1 p.2

def canon (p : Edge) : Edge := (key p, max p.1 p.2)

def Before (c : Int) (p q : Edge) : Prop :=
  key p < key q ∧ Apart c p q

private theorem away {a b : Int} {P : Int → Prop} :
    (¬P a ∧ ¬P b) ↔ (∀ x, (x = a ∨ x = b) → P x → False) := by
  simp

instance (c : Int) (p q : Edge) : Decidable (Apart c p q) :=
  decidable_of_iff ((¬ Primary q p.1 ∧ ¬ Primary q p.2) ∧
   (¬ Label c q ((p.1-p.2).natAbs : Int) ∧ ¬ Label c q (p.1+p.2-c)))
    (and_congr away away)

instance (c : Int) (p q : Edge) : Decidable (Before c p q) :=
  inferInstanceAs (Decidable (key p < key q ∧ Apart c p q))

def indices (k : Nat) : List Int :=
  (List.range (2*k)).map (fun i : Nat => (i : Int) + 1)

def grid (k : Nat) : List Edge :=
  (indices k).flatMap (fun i => (indices k).map (fun j => (i,j)))

def edges (k : Nat) : List Edge :=
  (grid k).filter (fun p => decide (p.1 < p.2))

/-- Extend the current prefix only by compatible edges. -/
def gen (c : Int) : Nat → List Edge → List (List Edge)
  | 0, _ => [[]]
  | n+1, u => u.flatMap (fun p =>
    (gen c n (u.filter (fun q => decide (Before c p q)))).map (List.cons p))

def pairings (k : Nat) (c : Int) := gen c k (edges k)

def orient : List Edge → List (List Edge)
  | [] => [[]]
  | p :: ps =>
    let rest := orient ps
    rest.map (List.cons p) ++ rest.map (List.cons p.swap)

def placements (k : Nat) (c : Int) := (pairings k c).flatMap orient

theorem mem_indices {k : Nat} {x : Int} :
    x ∈ indices k ↔ 1 ≤ x ∧ x ≤ 2*(k:Int) := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro hx
    exact ⟨(x-1).toNat, by omega, by omega⟩

theorem nd_indices (k : Nat) : (indices k).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp (fun {_ _} ne h => by omega))

theorem mem_grid {k : Nat} {p : Edge} :
    p ∈ grid k ↔ p.1 ∈ indices k ∧ p.2 ∈ indices k := by
  obtain ⟨i,j⟩ := p
  simp [grid]

theorem nd_grid (k : Nat) : (grid k).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ =>
    List.pairwise_map.mpr ((nd_indices k).imp fun {_ _} ne h => ne (Prod.mk.inj h).2),
    (nd_indices k).imp ?_⟩
  intro i j ne x hx y hy h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  exact ne (Prod.mk.inj h).1

theorem nd_edges (k : Nat) : (edges k).Nodup := (nd_grid k).filter _

theorem mem_edges {k : Nat} {p : Edge} :
    p ∈ edges k ↔ Valid k p ∧ p.1 < p.2 := by
  simp only [edges, List.mem_filter, mem_grid, mem_indices, decide_eq_true_eq, Valid]
  omega

private theorem nd_cons_map {α : Type} (p : α) {xs : List (List α)} (nd : xs.Nodup) :
    (xs.map (List.cons p)).Nodup :=
  List.pairwise_map.mpr (nd.imp fun {_ _} ne he => ne (List.cons.inj he).2)

theorem nd_gen (c : Int) (n : Nat) {u : List Edge} (nd : u.Nodup) :
    (gen c n u).Nodup := by
  induction n generalizing u with
  | zero => simp [gen]
  | succ n ih =>
    rw [gen]
    refine List.pairwise_flatMap.mpr ⟨fun p _ => nd_cons_map p (ih (nd.filter _)),
      nd.imp ?_⟩
    intro i j ne x hx y hy he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (List.cons.inj he).1

theorem mem_gen {c : Int} {n : Nat} {u xs : List Edge} :
    xs ∈ gen c n u ↔
      xs.length = n ∧ (∀ p ∈ xs, p ∈ u) ∧ xs.Pairwise (Before c) := by
  induction n generalizing xs u with
  | zero => cases xs <;> simp [gen]
  | succ n ih =>
    cases xs with
    | nil => simp [gen]
    | cons x xs =>
      simp only [gen, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons, List.pairwise_cons, ih,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨a,ha,ys,⟨len,all,ok⟩,rfl,rfl⟩
        exact ⟨len, ⟨ha, fun p hp => (all p hp).1⟩, fun p hp => (all p hp).2, ok⟩
      · rintro ⟨len,⟨ha,all⟩,ok,pw⟩
        exact ⟨x,ha,xs,⟨len,fun p hp => ⟨all p hp,ok p hp⟩,pw⟩,rfl,rfl⟩

theorem nd_pairings (k : Nat) (c : Int) : (pairings k c).Nodup :=
  nd_gen c k (nd_edges k)

theorem mem_pairings {k : Nat} {c : Int} {ps : List Edge} :
    ps ∈ pairings k c ↔ ps.length = k ∧
      (∀ p ∈ ps, Valid k p ∧ p.1 < p.2) ∧ ps.Pairwise (Before c) := by
  simp only [pairings, mem_gen, mem_edges]

theorem orient_length (ps : List Edge) : (orient ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [orient, List.length_append, List.length_map, ih,
      List.length_cons, Nat.pow_succ]
    omega

private theorem canon_eq {p q : Edge} (h : p.1 < p.2) :
    canon q = p ↔ q = p ∨ q = p.swap := by
  simp only [canon, key, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
  omega

theorem mem_orient {ps xs : List Edge} (h : ∀ p ∈ ps, p.1 < p.2) :
    xs ∈ orient ps ↔ xs.map canon = ps := by
  induction ps generalizing xs with
  | nil => simp [orient]
  | cons p ps ih =>
    obtain ⟨hl,ht⟩ := List.forall_mem_cons.mp h
    cases xs with
    | nil => simp [orient]
    | cons q qs =>
      simp only [orient, List.mem_append, List.mem_map, List.cons.injEq, List.map_cons, ih ht,
        canon_eq hl]
      constructor
      · rintro (⟨ys,hy,rfl,rfl⟩|⟨ys,hy,rfl,rfl⟩)
        · exact ⟨Or.inl rfl,hy⟩
        · exact ⟨Or.inr rfl,hy⟩
      · rintro ⟨(rfl|rfl),hy⟩
        · exact Or.inl ⟨qs,hy,rfl,rfl⟩
        · exact Or.inr ⟨qs,hy,rfl,rfl⟩

theorem nd_orient {ps : List Edge} (h : ∀ p ∈ ps, p.1 < p.2) :
    (orient ps).Nodup := by
  induction ps with
  | nil => simp [orient]
  | cons p ps ih =>
    obtain ⟨hl,ht⟩ := List.forall_mem_cons.mp h
    rw [orient]
    refine List.pairwise_append.mpr ⟨nd_cons_map p (ih ht),
      nd_cons_map p.swap (ih ht), ?_⟩
    intro x hx y hy he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    have bad : p.1 = p.2 := congrArg Prod.fst (List.cons.inj he).1
    omega

theorem nd_placements (k : Nat) (c : Int) : (placements k c).Nodup := by
  have strict : ∀ ps ∈ pairings k c, ∀ p ∈ ps, p.1 < p.2 :=
    fun _ h p hp => ((mem_pairings.mp h).2.1 p hp).2
  refine List.pairwise_flatMap.mpr ⟨fun ps h => nd_orient (strict ps h),
    (nd_pairings k c).imp_of_mem ?_⟩
  intro ps qs hp hq ne x hx y hy he
  subst y
  exact ne (((mem_orient (strict ps hp)).mp hx).symm.trans ((mem_orient (strict qs hq)).mp hy))

private theorem length_fibres (k : Nat) {u : List (List Edge)}
    (len : ∀ ps ∈ u, ps.length = k) :
    (u.flatMap orient).length = 2^k * u.length := by
  induction u with
  | nil => simp
  | cons ps u ih =>
    obtain ⟨l,ls⟩ := List.forall_mem_cons.mp len
    simp only [List.flatMap_cons, List.length_append, orient_length, l,
      ih ls, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Every matching has exactly two independent orientations per pair. -/
theorem count_factor (k : Nat) (c : Int) :
    (placements k c).length = 2^k * (pairings k c).length :=
  length_fibres k (fun _ h => (mem_pairings.mp h).1)

theorem normal_iff {k : Nat} {c : Int} {xs : List Edge} :
    xs ∈ placements k c ↔ xs.map canon ∈ pairings k c := by
  rw [placements, List.mem_flatMap]
  constructor
  · rintro ⟨ps,hp,hx⟩
    have strict : ∀ p ∈ ps, p.1 < p.2 := fun p h => ((mem_pairings.mp hp).2.1 p h).2
    exact (mem_orient strict).mp hx ▸ hp
  · intro h
    have strict : ∀ p ∈ xs.map canon, p.1 < p.2 :=
      fun p hp => ((mem_pairings.mp h).2.1 p hp).2
    exact ⟨_,h, (mem_orient strict).mpr rfl⟩

theorem valid_canon {k : Nat} {p : Edge} :
    (Valid k (canon p) ∧ (canon p).1 < (canon p).2) ↔ Valid k p := by
  simp only [Valid, canon, key]
  omega

theorem primary_canon (p : Edge) (i : Int) : Primary (canon p) i ↔ Primary p i := by
  simp only [Primary, canon, key]
  omega

theorem label_canon (p : Edge) (c d : Int) : Label c (canon p) d ↔ Label c p d := by
  simp only [Label, canon, key]
  omega

theorem before_canon (c : Int) (p q : Edge) :
    Before c (canon p) (canon q) ↔ Before c p q := by
  have same (x : Edge) : key (canon x) = key x := by
    simp only [key, canon]
    omega
  simp only [Before, same, Apart, primary_canon, label_canon]

theorem mem_placements {k : Nat} {c : Int} {ps : List Edge} :
    ps ∈ placements k c ↔ ps.length = k ∧ (∀ p ∈ ps, Valid k p) ∧
      ps.Pairwise (Before c) := by
  simp only [normal_iff, mem_pairings, List.length_map, List.forall_mem_map, valid_canon,
    List.pairwise_map, before_canon]

end QueensOrient
