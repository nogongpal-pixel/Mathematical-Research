import Base

/-! Gap partitions and their hooks counted by individual Ferrers cells. -/

noncomputable section
open Finset
namespace Hook

/-- Candidate lists of length at most m, with each entry at most n. -/
private def candidates (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => insert [] ((range (n+1)).biUnion fun k =>
      (candidates n m).image (List.cons k))

private theorem mem_candidates {r : List ℕ} {n m : ℕ} :
    r ∈ candidates n m ↔ r.length ≤ m ∧ ∀ k ∈ r, k ≤ n := by
  induction m generalizing r with
  | zero => cases r <;> simp [candidates]
  | succ m ih =>
    cases r with
    | nil => simp [candidates]
    | cons k r =>
      simp [candidates, ih, Nat.lt_succ_iff]
      tauto

private theorem length_le_weight {r : List ℕ} (h : ∀ k ∈ r, 0 < k) :
    r.length ≤ r.sum := by
  induction r with
  | nil => simp
  | cons k r ih =>
    have hk := h k (by simp)
    have hr := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons, List.sum_cons]
    omega

/-- For the first little Göllnitz identity, also exclude two odd parts at distance two. -/
def gapCondition (little : Bool) (k j : ℕ) : Prop :=
  j + 2 ≤ k ∧ (little = true → j % 2 = 1 → j + 2 ≠ k)

def gapPartitions (little : Bool) (n : ℕ) : Finset (List ℕ) := by
  classical
  exact (candidates n n).filter fun r =>
    r.sum = n ∧ (∀ k ∈ r, 0 < k) ∧ r.Pairwise (gapCondition little)

theorem mem_gapPartitions {little : Bool} {n : ℕ} {r : List ℕ} :
    r ∈ gapPartitions little n ↔
      r.sum = n ∧ (∀ k ∈ r, 0 < k) ∧ r.Pairwise (gapCondition little) := by
  classical
  unfold gapPartitions
  rw [mem_filter, mem_candidates]
  exact ⟨And.right, fun h => ⟨⟨(length_le_weight h.2.1).trans_eq h.1,
    fun _ hk => (List.le_sum_of_mem hk).trans_eq h.1⟩, h⟩⟩

/-- The column j is zero-based. The first term includes the cell itself. -/
def cell (k : ℕ) (below : List ℕ) (j : ℕ) : ℕ :=
  k - j + (below.filter fun b => decide (j < b)).length

def rowHits (k : ℕ) (below : List ℕ) (t : ℕ) : ℕ :=
  ((range k).filter fun j => cell k below j = t).card

def hits (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | k::r => rowHits k r t + hits t r

def gapHooks (little : Bool) (t n : ℕ) : ℝ :=
  ∑ r ∈ gapPartitions little n, (hits t r : ℝ)

private theorem col_le {i j : ℕ} (hij : i < j) (r : List ℕ) :
    (r.filter fun b => decide (j < b)).length ≤
    (r.filter fun b => decide (i < b)).length := by
  induction r with
  | nil => simp
  | cons k r ih =>
    by_cases h : j < k
    · simp [h, hij.trans h, ih]
    · by_cases h' : i < k <;> simp [h, h', ih]
      omega

theorem cell_decreases {i j k : ℕ} (hij : i < j) (hjk : j < k) (below : List ℕ) :
    cell k below j < cell k below i := by
  unfold cell
  have h := col_le hij below
  omega

private theorem at_most_one (k : ℕ) (r : List ℕ) (t : ℕ) : rowHits k r t ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  simp only [mem_filter, mem_range] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · have := cell_decreases h hj.1 r
    omega
  · exact h
  · have := cell_decreases h hi.1 r
    omega

private theorem has_one {k : ℕ} {r : List ℕ} (hk : 0 < k) (hr : ∀ j ∈ r, j < k) :
    1 ≤ rowHits k r 1 := by
  apply card_pos.mpr
  refine ⟨k-1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
  have h : (r.filter fun b => decide (k-1 < b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b hb
    simp only [decide_eq_true_eq]
    have := hr b hb
    omega
  rw [cell, h, List.length_nil]
  omega

private theorem hits_le {little : Bool} {r : List ℕ} (t : ℕ)
    (hp : ∀ k ∈ r, 0 < k) (hg : r.Pairwise (gapCondition little)) :
    hits t r ≤ hits 1 r := by
  induction r with
  | nil => simp [hits]
  | cons k r ih =>
    obtain ⟨hk, hr⟩ := List.pairwise_cons.mp hg
    have h : ∀ j ∈ r, j < k := by
      intro j hj
      have := (hk j hj).1
      omega
    exact Nat.add_le_add ((at_most_one k r t).trans (has_one (hp k (by simp)) h))
      (ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) hr)

theorem gap_le (little : Bool) (t n : ℕ) : gapHooks little t n ≤ gapHooks little 1 n := by
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_, hp, hg⟩ := mem_gapPartitions.mp hr
  exact Nat.cast_le.mpr (hits_le t hp hg)

end Hook
