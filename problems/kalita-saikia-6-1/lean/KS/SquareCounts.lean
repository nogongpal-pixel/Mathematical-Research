import KS.MixRows

namespace KS
open Mix Finset

theorem sq2_R (n : ℕ) : cf n (S^2) = R 1 n := by
  rw [pow_two,coeff_S_mul n n _ le_rfl,R_rows 1 n n (by decide) le_rfl]
  simp only [row,one_dvd,and_true,Nat.div_one,S,cf,PowerSeries.coeff_mk]

theorem sq2_three {n : ℕ} (h : n%8=3) : cf n (S^2) = 0 := by
  rw [sq2_R,R]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg ?_
  have hi := mix_sq_mod8 i
  have hj := mix_sq_mod8 j
  omega

theorem R2_five {n : ℕ} (h : n%8=5) : R 2 n=0 := by
  rw [R]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg ?_
  have hi := mix_sq_mod8 i
  have hj := mix_sq_mod8 j
  omega

private lemma row4 {n : ℕ} (h : n%8=5) (i : ℕ) :
    row 4 n i = if i%2=1 then row 1 n i else 0 := by
  have hi := sq2m i
  by_cases ho : i%2=1
  · have hi' := odd_square i ho
    rw [if_pos ho]
    unfold row
    by_cases hl : i^2 ≤ n
    · have hm : 4 ∣ n-i^2 := by omega
      rw [if_pos ⟨by omega,hl,hm⟩, if_pos ⟨by omega,hl,one_dvd _⟩,Nat.div_one]
      have he := sq_four ((n-i^2)/4)
      rw [Nat.mul_div_cancel' hm] at he
      exact he.symm
    · simp [hl]
  · rw [if_neg ho,row,if_neg (by omega)]

private lemma add_cell {n : ℕ} (h : n%8=5) (i j : ℕ) :
    cell 1 n i j =
      (if i%2=1 then cell 1 n i j else 0) +
      (if j%2=1 then cell 1 n j i else 0) := by
  have hi := sq2m i
  have hj := sq2m j
  unfold cell
  simp only [one_mul]
  split_ifs <;> omega

theorem sq2_five {n : ℕ} (h : n%8=5) : cf n (S^2)=2*R 4 n := by
  rw [sq2_R,R_expand 1 n n (by decide) le_rfl, R_rows 4 n n (by decide) le_rfl]
  let t := fun i j => if i%2=1 then cell 1 n i j else 0
  have he : ∀ i, row 4 n i = ∑ j ∈ range (n+1), t i j := by
    intro i
    simp only [t, sum_ite_irrel, sum_cell 1 n i n (by decide) le_rfl, sum_const_zero, row4 h]
  have hsplit (i j : ℕ) : cell 1 n i j=t i j+t j i := add_cell h i j
  simp only [hsplit, sum_add_distrib, he, two_mul]
  congr 1
  rw [sum_comm]

theorem sq3_parity (n : ℕ) : 2 ∣ (cf n (S^3) - R 2 n) := by
  rw [pow_succ', coeff_S_mul n n _ le_rfl, R_expand 2 n n (by decide) le_rfl,
    ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  by_cases hi : 0<i ∧ i^2 ≤ n
  · rw [if_pos hi,sq2_R,R_expand 1 (n-i^2) n (by decide) (by omega)]
    have hd := sum_diag (range (n+1)) (cell 1 (n-i^2)) (by
      intro x y
      unfold cell
      simp only [one_mul]
      split_ifs <;> omega)
    have he : ∀ j, cell 1 (n-i^2) j j = cell 2 n i j := by
      intro j
      unfold cell
      simp only [one_mul]
      split_ifs <;> omega
    simp only [he] at hd
    exact hd
  · rw [if_neg hi,sum_eq_zero (f:=cell 2 n i) (fun j _ => ?_)]
    · simp
    · unfold cell
      apply if_neg
      omega

end KS
