import Counts
import Mathlib.Combinatorics.Enumerative.Partition

/-!
# Local counts for congruence partitions

Partitions are multisets of positive integers. Splitting according to the
presence of a shorter part and deleting one copy gives the signed recurrence
in `row`, including the case of negative residual weight.
-/

noncomputable section
open Finset
namespace Hook

/-- All partitions with the prescribed weight and permitted residues. -/
def parts (M : ℕ) (S : Finset ℕ) (z : ℤ) : Finset (Multiset ℕ) := by
  classical
  exact ((univ : Finset (Nat.Partition z.toNat)).image Nat.Partition.parts).filter
    (fun x => (x.sum : ℤ) = z ∧ ∀ j ∈ x, allowed M S j)

variable {M : ℕ} {S : Finset ℕ} {z : ℤ} {x : Multiset ℕ} {k j : ℕ}

theorem mem_parts : x ∈ parts M S z ↔ (x.sum : ℤ) = z ∧ ∀ j ∈ x, allowed M S j := by
  classical
  rw [parts, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact mem_image.mpr ⟨⟨x, fun {i} hi => (h.2 i hi).1, by rw [← h.1, Int.toNat_natCast]⟩,
    mem_univ _, rfl⟩

/-- Number of allowed partitions, with zero extension to negative arguments. -/
def pCount (M : ℕ) (S : Finset ℕ) (z : ℤ) : ℝ := (parts M S z).card

/-- Number of rows whose lengths occur in js, with multiplicity. -/
def leg (js : List ℕ) (x : Multiset ℕ) : ℕ := (js.map x.count).sum

/-- A block of equal rows gives one marked cell exactly when the residual
    height lies strictly above the shorter rows and within this block. -/
def rowCount (M : ℕ) (S : Finset ℕ) (k : ℕ) (js : List ℕ) (h : ℕ) (z : ℤ) : ℝ :=
  ((parts M S z).filter fun x => leg js x < h ∧ h ≤ leg js x + x.count k).card

theorem cons_mem_parts (hj : allowed M S j) :
    j ::ₘ x ∈ parts M S z ↔ x ∈ parts M S (z-j) := by
  rw [mem_parts, mem_parts, Multiset.sum_cons, Nat.cast_add]
  constructor
  · rintro ⟨hs, ha⟩
    exact ⟨by omega, fun i hi => ha i (Multiset.mem_cons_of_mem hi)⟩
  · rintro ⟨hs, ha⟩
    refine ⟨by omega, ?_⟩
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact hj
    · exact ha i hi

theorem pCount_valid (h1 : allowed M S 1) : valid (pCount M S) := by
  refine ⟨monotone_int_of_le_succ ?_, ?_, ?_⟩
  · intro z
    unfold pCount
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun x => 1 ::ₘ x)
    · intro x hx
      change 1 ::ₘ x ∈ parts M S (z+1)
      rw [cons_mem_parts h1]
      simpa using hx
    · intro a _ b _ hab
      exact (Multiset.cons_inj_right 1).mp hab
  · intro z hz
    have he : parts M S z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have := (mem_parts.mp hx).1
      omega
    simp [pCount, he]
  · intro z
    unfold pCount
    positivity

private def selected (M : ℕ) (S : Finset ℕ) (z : ℤ) (P : Multiset ℕ → Prop) : Finset (Multiset ℕ) := by
  classical
  exact (parts M S z).filter P

private theorem mem_selected {P : Multiset ℕ → Prop} :
    x ∈ selected M S z P ↔ x ∈ parts M S z ∧ P x := by
  classical
  exact mem_filter

private def cnt (M : ℕ) (S : Finset ℕ) (z : ℤ) (P : Multiset ℕ → Prop) : ℝ :=
  (selected M S z P).card

private theorem cnt_congr {P Q : Multiset ℕ → Prop} (he : ∀ x, P x ↔ Q x) :
    cnt M S z P = cnt M S z Q := by
  rw [funext fun x => propext (he x)]

/-- The second summand comes from inserting a copy of j. -/
private theorem cnt_split (hj : allowed M S j) (z : ℤ) (P : Multiset ℕ → Prop) :
    cnt M S z P = cnt M S z (fun x => j ∉ x ∧ P x)
      + cnt M S (z-j) (fun x => P (j ::ₘ x)) := by
  classical
  let A := selected M S z (fun x => j ∉ x ∧ P x)
  let B := selected M S (z-j) (fun x => P (j ::ₘ x))
  let ins := fun x : Multiset ℕ => j ::ₘ x
  have hinj : Function.Injective ins := fun _ _ h => (Multiset.cons_inj_right j).mp h
  have dis : Disjoint A (B.image ins) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy'
    exact (mem_selected.mp hy).2.1 (Multiset.mem_cons_self j x)
  have eq : selected M S z P = A ∪ B.image ins := by
    ext x
    rw [mem_selected, mem_union]
    constructor
    · rintro ⟨hx, hp⟩
      by_cases h : j ∈ x
      · obtain ⟨y, rfl⟩ := Multiset.exists_cons_of_mem h
        exact Or.inr (mem_image.mpr ⟨y, mem_selected.mpr
          ⟨(cons_mem_parts hj).mp hx, hp⟩, rfl⟩)
      · exact Or.inl (mem_selected.mpr ⟨hx, h, hp⟩)
    · rintro (ha | hb)
      · obtain ⟨hx, _, hp⟩ := mem_selected.mp ha
        exact ⟨hx, hp⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
        obtain ⟨hy', hp⟩ := mem_selected.mp hy
        exact ⟨(cons_mem_parts hj).mpr hy', hp⟩
  unfold cnt
  rw [eq, card_union_of_disjoint dis, card_image_of_injective _ hinj, Nat.cast_add]

private theorem cnt_row (M : ℕ) (S : Finset ℕ) (k : ℕ) (js : List ℕ) (h : ℕ) (z : ℤ) :
    rowCount M S k js h z = cnt M S z
      (fun x => leg js x < h ∧ h ≤ leg js x + x.count k) := by
  classical
  unfold cnt rowCount selected
  apply congrArg (fun q : Finset (Multiset ℕ) => (q.card : ℝ))
  ext x
  simp

private theorem cnt_thresh (hk : allowed M S k) (h : ℕ) (z : ℤ) :
    cnt M S z (fun x => h ≤ x.count k) = pCount M S (z - ↑(h*k)) := by
  classical
  induction h generalizing z with
  | zero => simp [cnt, selected, pCount]
  | succ h ih =>
    rw [cnt_split hk]
    have hz : cnt M S z (fun x => k ∉ x ∧ h+1 ≤ x.count k) = 0 := by
      have e : (fun x : Multiset ℕ => k ∉ x ∧ h+1 ≤ x.count k) = (fun _ => False) := by
        funext x
        apply propext
        simp only [iff_false]
        rintro ⟨hn, hh⟩
        rw [Multiset.count_eq_zero_of_notMem hn] at hh
        omega
      rw [e]
      simp [cnt, selected]
    rw [hz, zero_add]
    simp only [Multiset.count_cons_self, Nat.succ_le_succ_iff, ih]
    congr 1
    rw [Nat.succ_mul, Nat.cast_add]
    omega

theorem leg_cons (j : ℕ) (js : List ℕ) (x : Multiset ℕ) :
    leg (j::js) x = x.count j + leg js x := by simp [leg]

theorem leg_ins {js : List ℕ} (hn : j ∉ js) (x : Multiset ℕ) :
    leg js (j ::ₘ x) = leg js x := by
  unfold leg
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact Multiset.count_cons_of_ne (fun e : i = j => hn (e ▸ hi)) x

private def event (k : ℕ) (js : List ℕ) (h : ℕ) (x : Multiset ℕ) :=
  leg js x < h ∧ h ≤ leg js x + x.count k

private theorem row_step (hj : allowed M S j) (hjk : j < k) (js : List ℕ) (hn : j ∉ js)
    (h : ℕ) (z : ℤ) :
    rowCount M S k (j::js) (h+1) z =
      rowCount M S k js (h+1) z - rowCount M S k js (h+1) (z-j)
        + rowCount M S k (j::js) h (z-j) := by
  simp only [cnt_row]
  change cnt M S z (event k (j::js) (h+1)) =
    cnt M S z (event k js (h+1)) - cnt M S (z-j) (event k js (h+1))
      + cnt M S (z-j) (event k (j::js) h)
  have absent : cnt M S z (fun x => j ∉ x ∧ event k (j::js) (h+1) x) =
      cnt M S z (fun x => j ∉ x ∧ event k js (h+1) x) := by
    apply cnt_congr
    intro x
    by_cases hx : j ∈ x
    · simp [hx]
    · simp [event, leg_cons, Multiset.count_eq_zero_of_notMem hx]
  have hit : cnt M S (z-j) (fun x => event k (j::js) (h+1) (j ::ₘ x)) =
      cnt M S (z-j) (event k (j::js) h) := by
    apply cnt_congr
    intro x
    simp only [event, leg_cons, Multiset.count_cons_self, leg_ins hn,
      Multiset.count_cons_of_ne hjk.ne']
    omega
  have skip : cnt M S (z-j) (fun x => event k js (h+1) (j ::ₘ x)) =
      cnt M S (z-j) (event k js (h+1)) := by
    apply cnt_congr
    intro x
    simp only [event, leg_ins hn, Multiset.count_cons_of_ne hjk.ne']
  rw [cnt_split hj z (event k (j::js) (h+1)), cnt_split hj z (event k js (h+1)),
    absent, hit, skip, add_sub_cancel_right]

/-- The signed recurrence represents the actual marked-cell count,
    for any list of distinct allowed shorter rows. -/
theorem row_eq_count (hk : allowed M S k) (js : List ℕ) (h : ℕ) (z : ℤ)
    (hd : js.Nodup) (hj : ∀ j ∈ js, allowed M S j ∧ j < k) :
    row (pCount M S) k js h z = rowCount M S k js h z := by
  suffices ∀ N : ℕ, js.length + h ≤ N →
      row (pCount M S) k js h z = rowCount M S k js h z from this _ le_rfl
  intro N
  induction N generalizing js h z with
  | zero =>
    intro hN
    have h0 : h = 0 := by omega
    simp [h0, row, rowCount]
  | succ N ih =>
    intro hN
    cases h with
    | zero => simp [row, rowCount]
    | succ h =>
      cases js with
      | nil =>
        rw [row, cnt_row, ← cnt_thresh hk]
        apply cnt_congr
        intro x
        simp [leg]
      | cons j js =>
        obtain ⟨hj', hjk⟩ := hj j (List.mem_cons_self ..)
        obtain ⟨hn, hd'⟩ := List.nodup_cons.mp hd
        have hj'' : ∀ i ∈ js, allowed M S i ∧ i < k :=
          fun i hi => hj i (List.mem_cons_of_mem _ hi)
        rw [row, row_step hj' hjk js hn h z,
          ih js (h+1) z hd' hj'' (by simp at hN; omega),
          ih js (h+1) (z-j) hd' hj'' (by simp at hN; omega),
          ih (j::js) h (z-j) hd hj (by omega)]

end Hook
