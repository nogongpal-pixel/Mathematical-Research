import LadderBox.SingletonSource

/-!
# Two-gap sources in the ladder box

All indices in the predicates below are zero based. The rows are classified
by numerator source, before subtracting the two singleton logarithms.
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n k p : ℕ} {i j : Fin n}

private theorem path_card {b : Bool} {l r : ℕ} (hr : r ≤ n) {D : Finset (Gap n)}
    (hD : ∀ a, a ∈ D ↔ a.1 = b ∧ l ≤ a.2.val ∧ a.2.val < r) :
    D.card = r - l :=
  have hh : D.card = (Ico l r).card :=
    card_bij (fun a _ => a.2.val)
      (fun a ha => mem_Ico.mpr ((hD a).mp ha).2)
      (fun a ha u hu he => Prod.ext (((hD a).mp ha).1.trans ((hD u).mp hu).1.symm) (Fin.ext he))
      (fun m hm =>
        let a : Gap n := (b, ⟨m, (mem_Ico.mp hm).2.trans_le hr⟩)
        ⟨a, (hD a).mpr ⟨rfl, mem_Ico.mp hm⟩, rfl⟩)
  hh.trans (Nat.card_Ico l r)

theorem posPath_card (b : Bool) (k : ℕ) (i : Fin n) :
    (posPath b k i).card = i.val + 1 - k :=
  path_card (b := b) i.isLt (fun _ => by simp only [mem_posPath, Nat.lt_succ_iff, Fin.le_def])

theorem negPath_card (b : Bool) (hk : k ≤ n) (i : Fin n) :
    (negPath b k i).card = k - i.val :=
  path_card (b := b) hk (fun _ => by simp only [mem_negPath, and_comm, Fin.le_def])

theorem diffPath_card (b : Bool) (hk : k ≤ n) (hji : j ≤ i) :
    (diffPath b k i j).card = (i.val + 1 - k - (j.val + 1 - k)) + (k - j.val) :=
  have hsub : posPath b k j ⊆ posPath b k i := fun _ ha =>
    let h := (mem_posPath b k).mp ha
    (mem_posPath b k).mpr ⟨h.1, h.2.1, h.2.2.trans hji⟩
  have hd : Disjoint (posPath b k i \ posPath b k j) (negPath b k j) :=
    disjoint_left.mpr fun _ ha hb =>
      (not_lt.mpr ((mem_posPath b k).mp (mem_sdiff.mp ha).1).2.1)
        ((mem_negPath b k).mp hb).2.1
  by rw [diffPath, card_union_of_disjoint hd, card_sdiff_of_subset hsub, posPath_card,
    posPath_card, negPath_card b hk]

/-- The exact site conditions for an ab term, in the order of the sources.
F9 is a pair of singleton terms and has no ab term. -/
def pairSource (k p : ℕ) (i : Fin n) (s : Source n) : Prop :=
  match s with
  | .base =>
      (i.val = k + 1 ∧ i.val < p) ∨                              -- F6
      (i.val = k ∧ k = p)                                        -- F10
  | .u j =>
      (j.val + 2 = k ∧ (i = j ∨ i.val = j.val + 1)) ∨            -- F1, both sites
      (j.val + 1 = k ∧ i.val = k ∧ k < p) ∨                      -- F4
      (k ≤ j.val ∧ j.val + 2 = i.val ∧ i.val < p) ∨              -- F7
      (i.val = p + 1 ∧ j = i) ∨                                  -- F8, right
      (i.val = p ∧ k < p ∧ j.val + 1 = p)                        -- F11
  | .v j =>
      (k = p ∧ j.val + 2 = k ∧ (i = j ∨ i.val = j.val + 1)) ∨    -- F1, tied
      (k + 1 = p ∧ i.val + 1 = k ∧ j = i) ∨                      -- F2
      (k + 1 = p ∧ i.val = k ∧ j = i) ∨                          -- F5
      (i.val = k + 1 ∧ p ≤ i.val ∧ j = i)                        -- F8, right
  | .uv j =>
      (k = p ∧ i.val + 1 = k ∧ j = i) ∨                          -- F3
      (k ≤ i.val ∧ i.val + 2 = p ∧ j = i) ∨                      -- F8, mixed
      (p ≤ j.val ∧ j.val + 1 = i.val)                            -- F12

set_option maxHeartbeats 1600000 in
theorem support_card_two_iff (hkp : k ≤ p) (hpn : p ≤ n)
    {s : Source n} (hs : s ∈ sources i) :
    (support k p i s).card = 2 ↔ pairSource k p i s := by
  rw [support, card_union_of_disjoint (side_disjoint _ _ _ _)]
  cases s <;> simp only [base_mem, u_mem, v_mem, uv_mem] at hs <;>
    simp (disch := assumption) [pairSource, side, posPath_card,
      diffPath_card _ (hkp.trans hpn), diffPath_card _ hpn] <;> omega

end LadderBox.OrderedGaps
