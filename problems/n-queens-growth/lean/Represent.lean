import Orient

/-!
# Canonical list representatives of geometric predicates

No quotient by list rearrangement is charged in the count, because distinct
edges have distinct smaller endpoints. Every geometric matching has exactly
one ordered representative.
-/
namespace QueensOrient
open QueensGeometry

theorem ends_nodup {k : Nat} {c : Int} {ps : List Edge}
    (valid : ∀ p ∈ ps, Valid k p) (ok : ps.Pairwise (Before c)) :
    (ps.flatMap (fun p => [p.1,p.2])).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,ok.imp ?_⟩
  · intro p hp
    exact List.nodup_cons.mpr ⟨by simpa using (valid p hp).2.2.2.2, by simp⟩
  · intro p q h x hx y hy he
    subst y
    exact h.2.1 x (by simpa [Primary] using hx) (by simpa [Primary] using hy)

theorem size_bound {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have tail : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun h => fresh (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem x hy))
    have le := ih nd' tail
    have pos : 0 < ys.length := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at le
    rw [List.length_cons]
    omega

def ends (ps : List Edge) := ps.flatMap (fun p => [p.1,p.2])

theorem mem_ends {ps : List Edge} {i : Int} :
    i ∈ ends ps ↔ ∃ p ∈ ps, Primary p i := by
  simp [ends, Primary]

theorem ends_length (ps : List Edge) : (ends ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    simp only [ends, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, Nat.mul_succ] at ih ⊢
    omega

theorem ends_sub {k : Nat} {ps : List Edge} (valid : ∀ p ∈ ps, Valid k p) :
    ∀ i ∈ ends ps, i ∈ indices k := by
  intro i hi
  obtain ⟨p,hp,h⟩ := mem_ends.mp hi
  have b := valid p hp
  apply mem_indices.mpr
  unfold Primary at h
  unfold Valid at b
  omega
private theorem rel_cases {α : Type} {R : α → α → Prop} {xs : List α}
    (ok : xs.Pairwise R) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) :
    x = y ∨ R x y ∨ R y x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    obtain ⟨ha,ok'⟩ := List.pairwise_cons.mp ok
    rcases List.mem_cons.mp hx with rfl|xTail <;>
      rcases List.mem_cons.mp hy with rfl|yTail
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ha _ yTail))
    · exact Or.inr (Or.inr (ha _ xTail))
    · exact ih ok' xTail yTail

theorem indices_length (k : Nat) : (indices k).length = 2*k := by
  simp [indices]

theorem matched {k : Nat} {c : Int} {ps : List Edge} (hp : ps ∈ placements k c) :
    Matching k c (fun p => p ∈ ps) := by
  obtain ⟨len,all,ok⟩ := mem_placements.mp hp
  refine ⟨all,?_,?_,?_⟩
  · intro i hi ht
    apply mem_ends.mp
    apply Classical.byContradiction
    intro missing
    have nd : (i :: ends ps).Nodup := List.nodup_cons.mpr ⟨missing,ends_nodup all ok⟩
    have sub : ∀ j ∈ i :: ends ps, j ∈ indices k :=
      List.forall_mem_cons.mpr ⟨mem_indices.mpr ⟨hi,ht⟩,ends_sub all⟩
    have le := size_bound nd sub
    rw [indices_length, List.length_cons, ends_length, len] at le
    omega
  · intro p q pIn qIn i pi qi
    rcases rel_cases ok pIn qIn with h|h|h
    · exact h
    · exact False.elim (h.2.1 i pi qi)
    · exact False.elim (h.2.1 i qi pi)
  · intro p q pIn qIn i pi qi
    rcases rel_cases ok pIn qIn with h|h|h
    · exact h
    · exact False.elim (h.2.2 i pi qi)
    · exact False.elim (h.2.2 i qi pi)

private def keyLE (p q : Edge) := decide (key p ≤ key q)

private theorem keyLE_sorted (ps : List Edge) :
    (ps.mergeSort keyLE).Pairwise (fun p q => keyLE p q = true) := by
  refine List.sorted_mergeSort ?_ ?_ ps
  · intro a b c
    simp only [keyLE, decide_eq_true_eq]
    omega
  · intro a b
    simp only [keyLE, Bool.or_eq_true, decide_eq_true_eq]
    omega

private theorem primary_key (p : Edge) : Primary p (key p) := by
  unfold Primary key
  omega

theorem exists_repr {k : Nat} {c : Int} {P : Config} (h : Matching k c P) :
    ∃ ps ∈ placements k c, ∀ p, p ∈ ps ↔ P p := by
  classical
  let xs := (grid k).filter (fun p => decide (P p))
  let ps := xs.mergeSort keyLE
  have nd : ps.Nodup := (List.mergeSort_perm xs keyLE).symm.nodup ((nd_grid k).filter _)
  have mem : ∀ p, p ∈ ps ↔ P p := by
    intro p
    simp only [ps, xs, List.mem_mergeSort, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hp => ⟨mem_grid.mpr ⟨mem_indices.mpr
      ⟨(h.bounds p hp).1,(h.bounds p hp).2.1⟩,mem_indices.mpr
      ⟨(h.bounds p hp).2.2.1,(h.bounds p hp).2.2.2.1⟩⟩, hp⟩⟩
  have ok : ps.Pairwise (Before c) := by
    have order : ps.Pairwise (fun p q => keyLE p q = true) := keyLE_sorted xs
    refine (order.and nd).imp_of_mem ?_
    intro p q hp hq ord
    have pp := (mem p).mp hp
    have qq := (mem q).mp hq
    have le := of_decide_eq_true ord.1
    have ne : key p ≠ key q := by
      intro eq
      exact ord.2 (h.prim p q pp qq (key p) (primary_key p)
        (eq.symm ▸ primary_key q))
    exact ⟨by omega,fun i pi qi => ord.2 (h.prim p q pp qq i pi qi),
      fun d pd qd => ord.2 (h.diag p q pp qq d pd qd)⟩
  have valid : ∀ p ∈ ps, Valid k p := fun p hp => h.bounds p ((mem p).mp hp)
  refine ⟨ps,mem_placements.mpr ⟨?_,valid,ok⟩,mem⟩
  have sub : ∀ i ∈ indices k, i ∈ ends ps := by
    intro i hi
    obtain ⟨p,hp,pi⟩ := h.cover i (mem_indices.mp hi).1 (mem_indices.mp hi).2
    exact mem_ends.mpr ⟨p,(mem p).mpr hp,pi⟩
  have le := size_bound (nd_indices k) sub
  have ge := size_bound (ends_nodup valid ok) (ends_sub valid)
  change (ends ps).length ≤ (indices k).length at ge
  rw [indices_length,ends_length] at le ge
  omega

private theorem sorted_ext {ps qs : List Edge}
    (hp : ps.Pairwise (fun p q => key p < key q))
    (hq : qs.Pairwise (fun p q => key p < key q))
    (same : ∀ p, p ∈ ps ↔ p ∈ qs) : ps = qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs => exact False.elim (by simpa using (same q).mpr (by simp))
  | cons p ps ih =>
    have ip := (same p).mp (by simp)
    cases qs with
    | nil => simp at ip
    | cons q qs =>
      have iq := (same q).mpr (by simp)
      obtain ⟨pmin,lp⟩ := List.pairwise_cons.mp hp
      obtain ⟨qmin,lq⟩ := List.pairwise_cons.mp hq
      have eq : p = q := by
        rcases List.mem_cons.mp ip with e|pi
        · exact e
        rcases List.mem_cons.mp iq with e|qi
        · exact e.symm
        have lt := pmin q qi
        have gt := qmin p pi
        omega
      subst q
      refine congrArg (List.cons p) (ih lp lq ?_)
      intro x
      constructor
      · intro hx
        rcases List.mem_cons.mp ((same x).mp (List.mem_cons_of_mem p hx)) with he|rest
        · subst x
          exact False.elim ((Int.lt_irrefl _) (pmin p hx))
        · exact rest
      · intro hx
        rcases List.mem_cons.mp ((same x).mpr (List.mem_cons_of_mem p hx)) with he|rest
        · subst x
          exact False.elim ((Int.lt_irrefl _) (qmin p hx))
        · exact rest

theorem repr_unique {k : Nat} {c : Int} {ps qs : List Edge}
    (hp : ps ∈ placements k c) (hq : qs ∈ placements k c)
    (same : ∀ p, p ∈ ps ↔ p ∈ qs) : ps = qs :=
  sorted_ext ((mem_placements.mp hp).2.2.imp (fun h => h.1))
    ((mem_placements.mp hq).2.2.imp (fun h => h.1)) same

theorem pairing_subset {k : Nat} {c : Int} {ps : List Edge}
    (hp : ps ∈ pairings k c) : ps ∈ placements k c :=
  let ⟨n,v,p⟩ := mem_pairings.mp hp
  mem_placements.mpr ⟨n,fun x h => (v x h).1,p⟩

theorem pairing_unique {k : Nat} {c : Int} {ps qs : List Edge}
    (hp : ps ∈ pairings k c) (hq : qs ∈ pairings k c) (perm : ps.Perm qs) : ps = qs :=
  repr_unique (pairing_subset hp) (pairing_subset hq) (fun _ => perm.mem_iff)

end QueensOrient
