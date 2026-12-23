import KS.ProdFactor

/-! Divisor sums in the first two terms of the product expansion. -/

namespace KS.Jacobi
open PowerSeries Finset
noncomputable section

def weighted (j : ℕ) : Series := mk fun n => if j ∣ n then ((n / j : ℕ) : ℤ) else 0

lemma weighted_shift {j : ℕ} (hj : 0 < j) :
    (1-q^j) * weighted j = y j := by
  ext n
  rw [sub_mul, one_mul, y, map_sub, map_sub, coeff_X_pow_mul', coeff_one]
  by_cases h : j ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [if_pos h]
    simp only [weighted, geo, coeff_mk, add_comm j d, Nat.add_sub_cancel,
      Nat.add_div_right d hj, Nat.dvd_add_self_right, if_neg (show d+j ≠ 0 by omega)]
    split <;> simp
  · have hn := Nat.lt_of_not_ge h
    rw [if_neg h]
    by_cases he : n = 0
    · simp [he,weighted,geo]
    · simp [weighted, geo, he, show ¬ j ∣ n from fun hd => h (Nat.le_of_dvd (by omega) hd)]

lemma weighted_eq {j : ℕ} (hj : 0 < j) :
    weighted j = y j ^ 2 + y j := by
  calc
    weighted j = (1-q^j) * geo j * weighted j := by rw [geo_mul hj, one_mul]
    _ = (1-q^j) * weighted j * geo j := mul_right_comm _ _ _
    _ = _ := by rw [weighted_shift hj, y]; ring

lemma sum_dvd {n m : ℕ} (h : 0 < m) (hm : m ≤ n) (f : ℕ → ℤ) :
    (∑ i ∈ range n, if i+1 ∣ m then f (i+1) else 0) = ∑ j ∈ m.divisors, f j := by
  rw [← sum_filter]
  refine sum_bij' (fun a _ => a+1) (fun b _ => b-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,h.ne'⟩
  · intro i hi
    have h1 := Nat.pos_of_mem_divisors hi
    have h2 := (Nat.mem_divisors.mp hi).1
    have h3 := Nat.le_of_dvd h h2
    exact mem_filter.mpr ⟨mem_range.mpr (show i-1 < n by omega),by rwa [Nat.sub_add_cancel h1]⟩
  · intro i _
    exact Nat.add_sub_cancel i 1
  · intro i hi
    exact Nat.sub_add_cancel (Nat.pos_of_mem_divisors hi)
  · intros
    rfl

def Y (n : ℕ) : Series := ∑ i ∈ range n, y (i+1)
def W (n : ℕ) : Series := ∑ i ∈ range n, weighted (i+1)

lemma Y_agree (n : ℕ) : Agree n (Y n) D := by
  intro m hm
  rw [Y, D, cf, cf, coeff_mk, map_sum, tau]
  simp only [y, geo, map_sub, coeff_mk, coeff_one]
  by_cases h : m = 0
  · simp [h]
  · simp only [h,if_false, sub_zero]
    convert sum_dvd (Nat.pos_of_ne_zero h) hm (fun _ => 1) using 1
    simp

lemma W_agree (n : ℕ) : Agree n (W n) L := by
  intro m hm
  rw [W, L, cf, cf, coeff_mk, map_sum, sigma]
  simp only [weighted, coeff_mk]
  by_cases h : m = 0
  · simp [h]
  · exact (sum_dvd (Nat.pos_of_ne_zero h) hm (fun j => ((m / j : ℕ) : ℤ))).trans
      (Nat.sum_div_divisors m (fun j => (j : ℤ)))

end
end KS.Jacobi
