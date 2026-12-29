import Chain

/-!
# Uniform positions in permutation-closed families

Reversal of a fixed initial segment exchanges its last letter with the
first. This is a measure-preserving involution on any duplicate-free
family closed under permutations. Summing over positions gives the exact
one-letter marginal with the denominator cleared.
-/
namespace QueensChain

variable {α : Type}

private theorem total_eq_on {xs : List α} {f g : α → Nat} (h : ∀ a ∈ xs, f a = g a) :
    total xs f = total xs g := congrArg List.sum (List.map_congr_left h)

theorem total_involution [DecidableEq α] {xs : List α} (nd : xs.Nodup) (r : α → α)
    (closed : ∀ x ∈ xs, r x ∈ xs) (inv : ∀ x ∈ xs, r (r x) = x) (f : α → Nat) :
    total xs (fun x => f (r x)) = total xs f := by
  let w := fun x y => indicator y (r x) * f y
  have row : total xs (fun x => total xs (w x)) = total xs (fun x => f (r x)) := by
    apply total_eq_on
    intro x hx
    calc
      _ = total xs (fun y => indicator y (r x) * f (r x)) := by
        apply total_eq_on
        intro y _
        by_cases e : y = r x <;> simp [w,indicator,e]
      _ = _ := by rw [total_mul,unique_hit nd (closed x hx),Nat.one_mul]
  rw [← row, interchange]
  apply total_eq_on
  intro y hy
  calc
    _ = total xs (fun x => indicator x (r y) * f y) := by
      apply total_eq_on
      intro x hx
      have iff : y = r x ↔ x = r y :=
        ⟨fun e => by rw [e,inv x hx],fun e => by rw [e,inv y hy]⟩
      simp only [w,indicator,iff]
    _ = _ := by rw [total_mul,unique_hit nd (closed y hy),Nat.one_mul]

private def revPrefix (i : Nat) (X : List α) := (X.take (i+1)).reverse ++ X.drop (i+1)

private theorem rev_perm (X : List α) (i : Nat) : (revPrefix i X).Perm X := by
  have h := (List.reverse_perm (X.take (i+1))).append_right (X.drop (i+1))
  rw [List.take_append_drop] at h
  exact h

private theorem rev_twice {X : List α} {i : Nat} (hi : i < X.length) :
    revPrefix i (revPrefix i X) = X := by
  have h : i+1 ≤ (X.take (i+1)).reverse.length := by simp; omega
  rw [revPrefix,revPrefix,List.take_append_of_le_length h,List.drop_append_of_le_length h]
  have e : (X.take (i+1)).reverse.length = i+1 := by simp; omega
  rw [List.take_of_length_le (Nat.le_of_eq e),List.drop_of_length_le (Nat.le_of_eq e),List.nil_append,
    List.reverse_reverse,List.take_append_drop]

variable [Inhabited α]

private theorem rev_next {X : List α} {i : Nat} (hi : i < X.length) :
    nextAt 0 (revPrefix i X) = nextAt i X := by
  rw [nextAt,nextAt, revPrefix,List.take_succ_eq_append_getElem hi,List.reverse_append,
    List.getElem?_eq_getElem hi]
  rfl

theorem indexed_total (X : List α) (f : α → Nat) :
    total (List.range X.length) (fun i => f (nextAt i X)) = total X f := by
  have h : (List.range X.length).map (fun i => nextAt i X) = X := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_map,List.getElem_range]
    simp [nextAt,List.getElem?_eq_getElem hi]
  unfold total
  rw [← h] -- recover the right-hand side from the indexed list
  simp only [List.map_map, List.length_map,List.length_range,Function.comp_def]
  rw [h]

variable [DecidableEq α] {paths : List (List α)} {K : Nat}

theorem uniform_total (nd : paths.Nodup) (len : ∀ X ∈ paths, X.length = K)
    (perm : ∀ X ∈ paths, ∀ Y, Y.Perm X → Y ∈ paths)
    (f : α → Nat) (i : Nat) (hi : i < K) :
    K * total paths (fun X => f (nextAt i X)) = total paths (fun X => total X f) := by
  have same (j : Nat) (hj : j < K) :
      total paths (fun X => f (nextAt j X)) = total paths (fun X => f (nextAt 0 X)) := by
    refine Eq.trans ?_ (total_involution nd (revPrefix j)
      (fun X hX => perm X hX _ (rev_perm X j))
      (fun X hX => rev_twice (by rw [len X hX]; exact hj)) (fun X => f (nextAt 0 X)))
    apply total_eq_on
    intro X hX
    rw [rev_next (by rw [len X hX]; exact hj)]
  calc
    _ = total (List.range K) (fun _ => total paths (fun X => f (nextAt i X))) := by
      rw [total_const,List.length_range]
    _ = total (List.range K) (fun j => total paths (fun X => f (nextAt j X))) := by
      exact total_eq_on (fun j hj => (same i hi).trans (same j (List.mem_range.mp hj)).symm)
    _ = total paths (fun X => total (List.range K) (fun j => f (nextAt j X))) :=
      interchange _ _ (fun j X => f (nextAt j X))
    _ = _ := by
      apply total_eq_on
      intro X hX
      rw [← len X hX,indexed_total]

end QueensChain
