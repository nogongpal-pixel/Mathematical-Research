module

public import MirrorPeriods.Index.Dominance

/-!
# Dominance of one term in the auxiliary integer
-/

@[expose] public section
namespace MirrorPeriods.Index

open Finset

variable {ι : Type} [Fintype ι] {a m : ι → ℤ} {r b : ℤ}

theorem sum_scaled (s : Finset ι) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hm : ∀ i, 0 < m i) (hs : ∀ i ∈ s, a i ≠ 0 → r*m i ≤ b) :
    r * |∑ i ∈ s, a i*m i| ≤ (∑ i, |a i|)*b := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr).trans ?_
  refine le_trans (b := (∑ i ∈ s, |a i|)*b) ?_
    (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun i _ _ => abs_nonneg (a i))) hb)
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases hz : a i = 0
  · simp [hz]
  rw [abs_mul, abs_of_pos (hm i), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hs i hi hz) (abs_nonneg _)

theorem winner (ha : ∃ i, a i ≠ 0) (hm : ∀ i, 0 < m i) (hr : 1 < r)
    (hz : ∑ i, |a i| < r)
    (hs : ∀ {i j}, i ≠ j → r*m i ≤ m j ∨ r*m j ≤ m i) :
    ∑ i, a i*m i ≠ 0 := by
  classical
  let s := univ.filter (fun i => a i ≠ 0)
  have hne : s.Nonempty := by simpa [s, Finset.Nonempty] using ha
  obtain ⟨i,hi,hmax⟩ := exists_max_image s m hne
  have hs' : ∀ j ∈ univ.erase i, a j ≠ 0 → r*m j ≤ m i := by
    intro j hj hj'
    refine (hs (mem_erase.mp hj).1).resolve_right ?_
    exact (hmax j (mem_filter.mpr ⟨mem_univ j, hj'⟩)).trans_lt
      (lt_mul_of_one_lt_left (hm i) hr) |>.not_ge
  have hu := sum_scaled _ (show 0 ≤ r by omega) (hm i).le hm hs'
  have hl : m i ≤ |a i*m i| := by
    rw [abs_mul, abs_of_pos (hm i)]
    exact le_mul_of_one_le_left (hm i).le (Int.one_le_abs (mem_filter.mp hi).2)
  rw [← add_sum_erase _ (fun j => a j*m j) (mem_univ i)]
  intro hd
  rw [eq_neg_of_add_eq_zero_left hd, abs_neg] at hl
  exact (mul_lt_mul_of_pos_right hz (hm i)).not_ge
    ((mul_le_mul_of_nonneg_left hl (show 0 ≤ r by omega)).trans hu)

variable {p d z s : ℤ} {l : ℕ}

theorem Gap.integer (h : Gap l p d s r) {a : Box l → ℤ}
    (ha : ∃ i, a i ≠ 0) (hz : ∑ i, |a i| < r) (hd : z ∣ ∑ i, a i*mon p d s i) :
    z ≤ p^(2*width l+2) := by
  have hr := h.r4
  have hn := winner ha h.mon_pos (show 1 < r by omega) hz h.separate
  refine (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)).trans ?_
  have hh : ∀ i ∈ univ, a i ≠ 0 → (1:ℤ)*mon p d s i ≤ p^(2*width l+1) :=
    fun i _ _ => by simpa using h.bound i
  have hu := sum_scaled _ zero_le_one (pow_pos h.pb _).le h.mon_pos hh
  rw [one_mul] at hu
  have hp := (le_mul_of_one_le_right (show 0 ≤ r by omega) h.d1).trans h.down
  rw [pow_succ p (2*width l+1), mul_comm]
  exact hu.trans (mul_le_mul_of_nonneg_right (hz.le.trans hp) (pow_pos h.pb _).le)

end MirrorPeriods.Index
