import LadderBox.GapSupport

/-! # Characterization of paths using exactly one gap -/

namespace LadderBox.OrderedGaps

open Finset

variable {n : ℕ} {i j : Fin n} {a : Gap n} {k : ℕ} {b : Bool}

private theorem uniquePair {D : Finset (Gap n)} (h : D = {a}) {x : Gap n} (hx : x ∈ D) :
    a = x := ((eq_singleton_iff_unique_mem.mp h).2 _ hx).symm

theorem posPath_singleton :
    posPath b k i = {a} ↔ a = (b, i) ∧ i.val = k :=
  ⟨fun h =>
    have hi : k ≤ i.val := le_of_not_gt fun hu =>
      (singleton_ne_empty a) (h.symm.trans ((posPath_empty b k).mpr hu))
    have ha := uniquePair h ((mem_posPath b k (a := (b,i))).mpr ⟨rfl, hi, le_rfl⟩)
    have ha' := uniquePair h ((mem_posPath b k (a := (b,⟨k, hi.trans_lt i.isLt⟩))).mpr
      ⟨rfl, le_rfl, hi⟩)
    ⟨ha, congrArg (fun x : Gap n => x.2.val) (ha.symm.trans ha')⟩,
   fun h => h.1.symm ▸ (show posPath b k i = {(b,i)} from
     Finset.ext fun ⟨u,v⟩ => by
       by_cases hu : u = b <;> simp [hu]
       omega)⟩

theorem diffPath_singleton (hk : k ≤ n) (hj : j ≤ i) :
    diffPath b k i j = {a} ↔ a = (b, i) ∧
      ((j = i ∧ i.val + 1 = k) ∨ (j.val + 1 = i.val ∧ k ≤ j.val)) :=
  ⟨fun h =>
    have hne : diffPath b k i j ≠ ∅ := h.symm ▸ singleton_ne_empty a
    have hne' := mt (diffPath_empty b k hj).mpr hne
    have ha : a = (b,i) :=
      uniquePair h (by simp [diffPath]; omega)
    if hneg : j.val < k then
      have hb := uniquePair h (show (b,j) ∈ diffPath b k i j by simp [diffPath, hneg])
      have hji := congrArg Prod.snd (hb.symm.trans ha)
      have ht : ¬ i.val + 1 < k := fun hi =>
        let u : Fin n := ⟨i.val + 1, hi.trans_le hk⟩
        have hu : (b,u) ∈ diffPath b k i j := mem_union_right _
          ((mem_negPath b k).mpr ⟨rfl, hi, hj.trans (Nat.le_succ i.val)⟩)
        have hh : i.val = i.val + 1 :=
          congrArg (fun x : Gap n => x.2.val) (ha.symm.trans (uniquePair h hu))
        by omega
      ⟨ha, Or.inl ⟨hji, by change j = i at hji; omega⟩⟩
    else
      have hlt : j.val + 1 ≤ i.val := by omega
      let u : Fin n := ⟨j.val + 1, hlt.trans_lt i.isLt⟩
      have hu : (b,u) ∈ diffPath b k i j :=
        mem_union_left _ (mem_sdiff.mpr
          ⟨(mem_posPath b k).mpr ⟨rfl, (le_of_not_gt hneg).trans (Nat.le_succ _), hlt⟩,
           fun ht => Nat.not_succ_le_self j.val ((mem_posPath b k).mp ht).2.2⟩)
      have hh : j.val + 1 = i.val :=
        congrArg (fun x : Gap n => x.2.val) ((uniquePair h hu).symm.trans ha)
      ⟨ha, Or.inr ⟨hh, le_of_not_gt hneg⟩⟩,
   fun h => h.1.symm ▸ (show diffPath b k i j = {(b,i)} from
     Finset.ext fun ⟨u,v⟩ => by
       by_cases hu : u = b <;> simp [hu, diffPath]
       omega)⟩

theorem support_singleton_split {p : ℕ} {s : Source n} :
    support k p i s = {a} ↔
    (side false k i s = {a} ∧ side true p i s = ∅) ∨
    (side false k i s = ∅ ∧ side true p i s = {a}) :=
  ⟨fun h =>
    have ha := mem_union.mp (eq_singleton_iff_unique_mem.mp h).1
    have h₁ := (subset_union_left (s₁ := side false k i s) (s₂ := side true p i s)).trans
      (show side false k i s ∪ side true p i s ⊆ {a} from h.le)
    have h₂ := (subset_union_right (s₁ := side false k i s) (s₂ := side true p i s)).trans
      (show side false k i s ∪ side true p i s ⊆ {a} from h.le)
    ha.elim
      (fun hl => Or.inl ⟨(Finset.Nonempty.subset_singleton_iff ⟨a, hl⟩).mp h₁,
        eq_empty_iff_forall_notMem.mpr fun _ hu => (disjoint_left.mp (side_disjoint k p i s) hl)
          ((mem_singleton.mp (h₂ hu)) ▸ hu)⟩)
      (fun hr => Or.inr ⟨eq_empty_iff_forall_notMem.mpr fun _ hu =>
        (disjoint_left.mp (side_disjoint k p i s).symm hr) ((mem_singleton.mp (h₁ hu)) ▸ hu),
        (Finset.Nonempty.subset_singleton_iff ⟨a, hr⟩).mp h₂⟩),
   fun h => h.elim (fun h => by simp [support, h.1, h.2])
      (fun h => by simp [support, h.1, h.2])⟩

end LadderBox.OrderedGaps
