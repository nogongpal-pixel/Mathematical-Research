import LadderBox.PairWeights

/-! # Evaluating the contributions of single sites and consecutive sites -/
namespace LadderBox.OrderedGaps
open Finset

variable {n k p : ℕ}

/-- A single event on a finite chain, allowing zero weights at missing endpoints. -/
theorem one_site_sum {P : Fin n → Prop} [DecidablePred P]
    (g : Fin n → ℝ) (c : ℝ) (j : ℕ)
    (unique : ∀ i, P i → i.val = j)
    (exists_of_ne : c ≠ 0 → ∃ i, P i)
    (value : ∀ i, P i → g i = c) :
    (∑ i, if P i then g i else 0) = c := by
  by_cases he : ∃ i, P i
  · obtain ⟨i, hi⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ i), if_pos hi, value i hi]
    exact fun j _ h => if_neg fun hj => h (Fin.ext ((unique j hj).trans (unique i hi).symm))
  simp only [not_exists] at he
  rw [sum_eq_zero (fun i _ => if_neg (he i))]
  exact (by_contra fun h => (not_exists.mpr he) (exists_of_ne h)).symm

theorem consecutive_sites_sum (hkp : k ≤ p) (hpn : p ≤ n) {P : Fin n → Prop}
    [DecidablePred P] (g : Fin n → ℝ)
    (sites : ∀ i, P i ↔ k + 2 ≤ i.val ∧ i.val < p)
    (value : ∀ i, P i → g i = ((n:ℝ)-i.val)*((n:ℝ)-i.val+1)) :
    (∑ i, if P i then g i else 0) =
    Rates.F₇ n k p (if k = p then 1 else 0) (if k + 1 = p then 1 else 0) := by
  rw [← sum_filter, Rates.F₇_eq_sum hkp hpn]
  refine sum_bij (fun i _ => n - i.val) ?_ ?_ ?_ ?_
  · intro i hi
    have := (sites i).mp (mem_filter.mp hi).2
    change n - i.val ∈ Ico (n-p+1) (n-k-1)
    exact mem_Ico.mpr (by omega)
  · intro i _ j _ h
    change n-i.val = n-j.val at h
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    let i : Fin n := ⟨n-j, by omega⟩
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, (sites i).mpr ?_⟩, ?_⟩ <;> dsimp [i] <;> omega
  · intro i hi
    rw [value i (mem_filter.mp hi).2, Nat.cast_sub i.isLt.le]

theorem positive_sites_sum (hpn : p ≤ n) {P : Fin n → Prop}
    [DecidablePred P] (g : Fin n → ℝ)
    (sites : ∀ i, P i ↔ p < i.val)
    (value : ∀ i, P i → g i = ((n:ℝ)-i.val)^2) (k d e : ℝ) :
    (∑ i, if P i then g i else 0) = Rates.F₁₂ n k p d e := by
  rw [← sum_filter, Rates.F₁₂_eq_sum hpn]
  refine sum_bij (fun i _ => n - i.val) ?_ ?_ ?_ ?_
  · intro i hi
    have := (sites i).mp (mem_filter.mp hi).2
    change n - i.val ∈ Ico 1 (n-p)
    exact mem_Ico.mpr (by omega)
  · intro i _ j _ h
    change n-i.val = n-j.val at h
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    let i : Fin n := ⟨n-j, by omega⟩
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, (sites i).mpr ?_⟩, ?_⟩ <;> dsimp [i] <;> omega
  · intro i hi
    rw [value i (mem_filter.mp hi).2, Nat.cast_sub i.isLt.le]

end LadderBox.OrderedGaps
