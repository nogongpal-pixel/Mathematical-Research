import MST87.QuintupleSum
namespace MST87.Seven
noncomputable section
open PowerSeries Finset Euler
namespace Quint
open Lattice

lemma x1_sq (j : ℕ) (x : ℤ) : (x1 j x:ℤ) = (6*(7*x+j-1)-1)^2 := by
  rw [int_x1]
  ring

lemma x2_sq (j : ℕ) (x : ℤ) : (x2 j x:ℤ) = (6*(-7*x-j-1)-1)^2 := by
  rw [int_x2]
  ring

lemma x1_inj (j : ℕ) : Function.Injective (x1 j) := by
  intro x y h
  have := sq_unique (y:=7*x+j-1) (z:=7*y+j-1) (by rw [←x1_sq,←x1_sq,h])
  omega

lemma x2_inj (j : ℕ) : Function.Injective (x2 j) := by
  intro x y h
  have := sq_unique (y:=-7*x-j-1) (z:=-7*y-j-1) (by rw [←x2_sq,←x2_sq,h])
  omega

lemma x_ne {j : ℕ} (hj : 1≤j) (hu : j≤3) (x y : ℤ) : x1 j x ≠ x2 j y := by
  intro h
  have := sq_unique (y:=7*x+j-1) (z:=-7*y-j-1) (by rw [←x1_sq,←x2_sq,h])
  omega

lemma W_hit {a : ℤ → ℕ} (ha : Function.Injective a)
    (hb : ∀ n x, a x ≤ n → x ∈ I n) (x : ℤ) : coeff (a x) (W a) = sg x := by
  rw [W,coeff_mk,sum_eq_single_of_mem x (hb _ _ le_rfl),if_pos rfl]
  exact fun y _ hy => if_neg (fun he => hy (ha he.symm))

lemma W_miss {a : ℤ → ℕ} {n : ℕ} (h : ¬∃z,n=a z) : coeff n (W a) = 0 := by
  rw [W,coeff_mk]
  exact sum_eq_zero fun z _ => if_neg (fun he => h ⟨z,he⟩)

lemma hit_sgn (x t : ℤ) (j : ℕ) (ht : t=7*x+j-1 ∨ t= -7*x-j-1) :
    -sg t= sg j * sg x := by
  rw [sg_val,sg_val,sg_val]
  split_ifs <;> omega

lemma mod7_sq (u : ℤ) {j : ℕ} (hj : 1≤j) (hu : j≤3) :
    u^2%7 = (j:ℤ)^2%7 ↔ (u%7=j ∨ u%7=7-j) := by
  rw [pow_two,Int.mul_emod]
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl <;>
    rcases (show u%7=0 ∨ u%7=1 ∨ u%7=2 ∨ u%7=3 ∨ u%7=4 ∨ u%7=5 ∨ u%7=6 by omega)
      with h|h|h|h|h|h|h <;> rw [h] <;> decide

lemma index7 {n j : ℕ} (hj : 1≤j) (hu : j≤3) (t : ℤ) (he : (n:ℤ)=(6*t-1)^2) :
    n%7=j^2%7 ↔ (6*t-1)%7=j ∨ (6*t-1)%7=7-j := by
  rw [← mod7_sq (6*t-1) hj hu, ←he, ←Int.ofNat_inj]
  push_cast
  rfl

lemma piece_cf (n j : ℕ) (hj : 1≤j) (hu : j≤3) :
    coeff n (piece (j^2%7)) = sg (j:ℤ) * coeff n (W (x1 j)+W (x2 j)) := by
  rw [piece,map_neg,coeff_proj,eta,map_add]
  by_cases h1 : ∃ x, n=x1 j x
  · rcases h1 with ⟨x,rfl⟩
    rw [if_pos ((index7 hj hu _ (x1_sq j x)).mpr (by omega)),euler_term _ _ (x1_sq j x),
      W_hit (x1_inj j) (fun _ _ => x1_bound hu),
      W_miss (a:=x2 j) (fun ⟨y,h⟩ => x_ne hj hu x y h),add_zero]
    exact hit_sgn x _ j (Or.inl rfl)
  rw [W_miss h1,zero_add]
  by_cases h2 : ∃ x, n=x2 j x
  · rcases h2 with ⟨x,rfl⟩
    rw [if_pos ((index7 hj hu _ (x2_sq j x)).mpr (by omega)),euler_term _ _ (x2_sq j x),
      W_hit (x2_inj j) (fun _ _ => x2_bound hu)]
    exact hit_sgn x _ j (Or.inr rfl)
  rw [W_miss h2,mul_zero]
  split_ifs with hn
  · rw [euler_zero,neg_zero]
    rintro ⟨t,ht⟩
    rcases (index7 hj hu t ht).mp hn with he | he
    · apply h2
      refine ⟨(-t-1-j)/7, Int.ofNat_inj.mp ?_⟩
      rw [x2_sq,show -7*((-t-1-j)/7)-j-1=t by omega, ht]
    · apply h1
      refine ⟨(t+1-j)/7, Int.ofNat_inj.mp ?_⟩
      rw [x1_sq,show 7*((t+1-j)/7)+j-1=t by omega, ht]
  · exact neg_zero

lemma hh_reflect {j k : ℕ} (hj : j+k=7) : hh j = hh k := by
  have h (x : ℤ) : y0 j x=y0 k (-x) := by
    apply Int.ofNat_inj.mp
    rw [int_y j (by omega),int_y k (by omega)]
    have hi : (j:ℤ)+k=7 := by omega
    linear_combination 168*x*hi
  rw [W_hh (by omega),W_hh (by omega)]
  ext n
  rw [W,W,coeff_mk,coeff_mk]
  refine sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
  · exact fun x hx => mem_Icc.mpr (by have := mem_Icc.mp hx; dsimp; omega)
  · exact fun x hx => mem_Icc.mpr (by have := mem_Icc.mp hx; dsimp; omega)
  · exact fun _ _ => neg_neg _
  · exact fun _ _ => neg_neg _
  · intro x _
    simp [h,sg]

lemma W_comb {j : ℕ} (hu : j ≤ 3) :
    (W (x1 j)+W (x2 j)) * hh j = X^(x1 j 0) * F 1176 * hh (2*j) := by
  rw [W_hh (show j ≤ 7 by omega),W_hh (show 2*j ≤ 7 by omega),W_product hu,W_x3]

lemma piece_one : piece 1 = -(W (x1 1)+W (x2 1)) := by
  ext n
  rw [map_neg]
  simpa only [show 1^2%7=1 by decide, show sg ((1:ℕ):ℤ)= -1 by decide, neg_one_mul]
    using piece_cf n 1 (by decide) (by decide)

lemma piece_four : piece 4 = W (x1 2)+W (x2 2) := by
  ext n
  simpa only [show 2^2%7=4 by decide, show sg ((2:ℕ):ℤ)= 1 by decide, one_mul]
    using piece_cf n 2 (by decide) (by decide)

lemma piece_two : piece 2 = -(W (x1 3)+W (x2 3)) := by
  ext n
  rw [map_neg]
  simpa only [show 3^2%7=2 by decide, show sg ((3:ℕ):ℤ)= -1 by decide, neg_one_mul]
    using piece_cf n 3 (by decide) (by decide)

end Quint

open Quint

theorem quint1 : X^48 * (piece 1 * hh 1) = -(base * hh 2) := by
  rw [piece_one,neg_mul,mul_neg,W_comb (show 1≤3 by decide),←mul_assoc,←mul_assoc,←pow_add,
    show 48+x1 1 0=49 by decide]
  rfl

theorem quint2 : X^24 * (piece 4 * hh 2) = base * hh 3 := by
  rw [piece_four,W_comb (show 2≤3 by decide),hh_reflect (show 2*2+3=7 by decide),
    ←mul_assoc,←mul_assoc,←pow_add,show 24+x1 2 0=49 by decide]
  rfl

theorem quint3 : piece 2 * hh 3 = -(X^72 * (base * hh 1)) := by
  rw [piece_two,neg_mul,W_comb (show 3≤3 by decide),hh_reflect (show 2*3+1=7 by decide),
    base,←mul_assoc (X^72),←mul_assoc (X^72),←pow_add,show x1 3 0=72+49 by decide]

end
end MST87.Seven
