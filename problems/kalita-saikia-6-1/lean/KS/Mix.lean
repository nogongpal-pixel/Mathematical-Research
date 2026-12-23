import KS.MixEven
import KS.MixOdd

namespace KS
open Finset
namespace Mix

lemma c_zero : c 0=0 := by simp [c,a,sq,tau]

lemma sc_coeff (n M : ℕ) (hl : n≤M) :
    cf n (C*S) = ∑ i ∈ range (M+1), if 0 < i then c (n-i^2) else 0 := by
  rw [mul_comm,coeff_S_mul _ M _ hl]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i^2≤n
  · simp [h,C,cf]
  · simp [h,Nat.sub_eq_zero_of_le (le_of_not_ge h),c_zero]

lemma c_split (N : ℕ) :
    cf (4*N) (C*S) =
    (∑ i ∈ range (4*N+1), if 0 < i then c (4*(N-i^2)) else 0) +
    ∑ i ∈ range (4*N+1), if i%2=1 then c (4*N-i^2) else 0 := by
  rw [sc_coeff (4*N) (4*N) le_rfl, ← sum_filter_add_sum_filter_not
    (range (4*N+1)) (fun i : ℕ => i%2=0)]
  congr 1
  · let s := (range (4*N+1)).filter (fun i => 2*i ≤ 4*N)
    have hs : s ⊆ range (4*N+1) := filter_subset _ _
    symm
    refine Eq.trans (sum_subset hs ?_).symm ?_
    · intro i hi h
      have hhi : ¬2*i≤4*N := fun he => h (mem_filter.mpr ⟨hi,he⟩)
      have := le_sq i
      simp [Nat.sub_eq_zero_of_le (by omega : N ≤ i^2), c_zero]
    · refine sum_bij' (fun i _ => 2*i) (fun j _ => j/2) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [s, mem_filter, mem_range] at hi ⊢
        omega
      · intro j hj
        simp only [s, mem_filter, mem_range] at hj ⊢
        omega
      · intro i _
        change 2*i/2=i
        omega
      · intro j hj
        have := (mem_filter.mp hj).2
        change 2*(j/2)=j
        omega
      · intro i _
        rw [four_sq,← Nat.mul_sub_left_distrib]
        simp
  · rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> omega

lemma diff_congr (h2 : ∀ {m : ℕ}, m%8=3 → 4 ∣ (2*R 2 m - tau m))
    (g N : ℕ) (hg : (g=2 ∧ N%8=3) ∨ (g=4 ∧ N%8=5)) :
    2 ∣ diff N (C*S) - R g N := by
  have ho := odd_c h2 (show Good N by unfold Good;tauto)
  have hh : 0<g := by omega
  rw [diff,c_split,sc_coeff N (4*N) (by omega),R_rows g N (4*N) hh (by omega),
    add_sub_right_comm, add_sub_right_comm]
  apply dvd_add _ ho
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  by_cases hi : 0<i <;> simpa only [hi, if_true, if_false, sub_zero] using row_even g N i hg

end Mix

theorem mix_diff (h2 : ∀ {m : ℕ}, m%8=3 → 4 ∣ (2*R 2 m - tau m))
    (h4 : ∀ {m : ℕ}, m%8=5 → 4 ∣ (2*R 4 m - tau m))
    {N : ℕ} (h : Good N) : 4 ∣ (2*diff N (C*S) - tau N) := by
  rcases h with h|h
  · have hA := Mix.diff_congr h2 2 N (.inl ⟨rfl,h⟩)
    have hB := h2 h
    omega
  · have hA := Mix.diff_congr h2 4 N (.inr ⟨rfl,h⟩)
    have hB := h4 h
    omega

end KS
