import Std

/-! A duplicate-free enumeration of all permutations of a list without
repetitions. The length is the factorial even if the input has repetitions. -/

namespace QueensPerm
variable {α : Type}

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def insertions (a : α) : List α → List (List α)
  | [] => [[a]]
  | x :: xs => (a :: x :: xs) :: (insertions a xs).map (List.cons x)

def permute : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permute xs).flatMap (insertions x)

theorem inserted_perm {a : α} {xs ys : List α} (h : ys ∈ insertions a xs) :
    ys.Perm (a :: xs) := by
  induction xs generalizing ys with
  | nil =>
    simp [insertions] at h
    exact h ▸ List.Perm.refl _
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he|hi
    · exact he ▸ List.Perm.refl _
    obtain ⟨ys,hm,rfl⟩ := List.mem_map.mp hi
    exact (List.Perm.cons x (ih hm)).trans (List.Perm.swap a x xs)

theorem insertions_complete (a : α) (ys zs : List α) :
    ys ++ (a :: zs) ∈ insertions a (ys ++ zs) := by
  induction ys with
  | nil =>
    cases zs <;> simp [insertions]
  | cons y ys ih =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem mem_permute {xs ys : List α} : ys ∈ permute xs ↔ ys.Perm xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [permute, List.mem_singleton]
    exact ⟨fun h => h ▸ List.Perm.nil,List.Perm.eq_nil⟩
  | cons x xs ih =>
    rw [permute,List.mem_flatMap]
    constructor
    · rintro ⟨zs,hz,h⟩
      exact (inserted_perm h).trans (List.Perm.cons x (ih.mp hz))
    · intro h
      obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mpr (by simp : x ∈ x :: xs))
      exact ⟨ls ++ rs,ih.mpr ((List.perm_middle.symm.trans h).cons_inv),
        insertions_complete x ls rs⟩

theorem length_insertions (a : α) (xs : List α) :
    (insertions a xs).length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [insertions,ih]

theorem flat_length {α β : Type} (f : α → List β) {xs : List α} {n : Nat}
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    simp only [List.flatMap_cons, List.length_append, hx, ih ht, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem length_permute (xs : List α) : (permute xs).length = fact xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [permute, List.length_cons, fact, ← ih]
    exact flat_length _ fun ys hy => by rw [length_insertions,(mem_permute.mp hy).length_eq]

theorem nd_insertions {a : α} {xs : List α} (fresh : a ∉ xs) :
    (insertions a xs).Nodup := by
  induction xs with
  | nil => simp [insertions]
  | cons x xs ih =>
    have ne : a ≠ x := fun e => fresh (List.mem_cons.mpr (Or.inl e))
    have absent : a ∉ xs := fun hx => fresh (List.mem_cons_of_mem x hx)
    rw [insertions,List.nodup_cons]
    refine ⟨?_, List.pairwise_map.mpr ((ih absent).imp fun {_ _} h eq =>
      h (List.cons.inj eq).2)⟩
    intro h
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    exact ne (List.cons.inj eq).1.symm

private theorem erase_insertions [DecidableEq α] {a : α} {xs ys : List α}
    (fresh : a ∉ xs) (h : ys ∈ insertions a xs) : ys.erase a = xs := by
  induction xs generalizing ys with
  | nil =>
    simp [insertions] at h
    simp [h]
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he|hm
    · rw [he,List.erase_cons_head]
    obtain ⟨_,hi,rfl⟩ := List.mem_map.mp hm
    have ne : x ≠ a := fun e => fresh (List.mem_cons.mpr (Or.inl e.symm))
    have absent : a ∉ xs := fun hx => fresh (List.mem_cons_of_mem x hx)
    rw [List.erase_cons_tail (by simpa using ne),ih absent hi]

theorem nd_permute {xs : List α} (nd : xs.Nodup) : (permute xs).Nodup := by
  classical
  induction xs with
  | nil => simp [permute]
  | cons x xs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have abs : ∀ ys ∈ permute xs, x ∉ ys :=
      fun _ hy hx => fresh ((mem_permute.mp hy).mem_iff.mp hx)
    rw [permute]
    refine List.pairwise_flatMap.mpr ⟨fun ys h => nd_insertions (abs ys h),
      (ih nd').imp_of_mem ?_⟩
    intro ys zs hy hz ne a ha b hb eq
    subst b
    exact ne ((erase_insertions (abs ys hy) ha).symm.trans (erase_insertions (abs zs hz) hb))

end QueensPerm
