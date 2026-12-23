import MST87.EulerCoeff
import MST87.JacobiSum
namespace MST87.Euler
noncomputable section
open PowerSeries Finset KS.Jacobi

lemma triple (N : ℕ) :
    (∑ z ∈ Icc (-(N:ℤ)) N, w 3 1 N N z) * f N 3 = f (3*N) 1 := by
  rw [MST87.Jacobi.product _ _ _ _ (by decide) (by decide)]
  induction N with
  | zero => simp [f]
  | succ N ih =>
    rw [prod_range_succ,prod_range_succ,fsucc, Nat.mul_succ, fsucc, fsucc (3*N+1),fsucc (3*N)]
    rw [← ih,one_mul,one_mul,one_mul,show 3*N+3-1=3*N+1+1 by omega]
    ring

lemma square_index (z : ℤ) : 24*(e 3 1 z:ℤ)+1=(6*z-1)^2 := by
  rw [e_cast 3 1 z (by decide)]
  have he : 2 ∣ ((3:ℕ):ℤ)*z*(z-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Int.even_mul_pred_self z)) _
  linear_combination 12 * Int.mul_ediv_cancel' he

lemma sq_unique {y z : ℤ} (h : (6*y-1)^2 = (6*z-1)^2) : y=z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> omega

lemma e_series (n : ℕ) :
    coeff n (F 1) = ∑ z ∈ Icc (-((3*n+3:ℕ):ℤ)) (3*n+3:ℕ),
      if n=e 3 1 z then (-1:ℤ)^z.natAbs else 0 := by
  let N := 3*n+3
  have h := ((Agree.refl (∑ z ∈ Icc (-(N:ℤ)) N,w 3 1 N N z)).mul
    (fac_agree (A:=3) (by decide) (n:=N) (k:=n) (by unfold N; omega))) n le_rfl
  rw [KS.cf, KS.cf, triple, sum_mul, map_sum] at h
  exact (F_stable (N:=3*N) (by decide) (by unfold N; omega)).trans
    (h.trans (sum_congr rfl (fun z hz => coeff_w 3 1 N n z (by decide) (by decide) le_rfl hz)))

lemma e_eq (z : ℤ) : coeff (e 3 1 z) (F 1) = (-1:ℤ)^z.natAbs := by
  have hz := e_bound 3 1 (e 3 1 z) z (by decide) (by decide) le_rfl
  rw [e_series, sum_eq_single_of_mem z (mem_Icc.mpr (by omega)), if_pos rfl]
  exact fun b _ hb => if_neg (fun h => hb (sq_unique (by
    rw [← square_index, ← square_index, h])))

lemma e_none (n : ℕ) (h : ¬ ∃ z : ℤ, n = e 3 1 z) : coeff n (F 1) = 0 := by
  rw [e_series]
  exact sum_eq_zero (fun z _ => if_neg (fun he => h ⟨z,he⟩))

lemma coeff_expansion (n : ℕ) :
    coeff n (X*F 24) =
      if 0 < n ∧ 24 ∣ n-1 then coeff ((n-1)/24) (F 1) else 0 := by
  rw [show F 24 = stretch 24 (by decide) (F 1) from (stretch_F 24 (by decide) 1 (by decide)).symm,
    ← pow_one (X:PS),coeff_X_pow_mul',coeff_stretch]
  simp only [ite_and, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

end
end MST87.Euler

namespace MST87
noncomputable section
open PowerSeries Euler

theorem euler_term (n : ℕ) (z : ℤ) (h : (n:ℤ)=(6*z-1)^2) :
    coeff n (X * F 24) = (-1:ℤ)^z.natAbs := by
  rw [← square_index] at h
  rw [coeff_expansion, if_pos (by omega), show (n-1)/24 = e 3 1 z by omega, e_eq]

theorem euler_zero (n : ℕ) (h : ¬ ∃ z : ℤ, (n:ℤ)=(6*z-1)^2) :
    coeff n (X * F 24) = 0 := by
  rw [coeff_expansion]
  split_ifs with hn
  · exact e_none _ (fun ⟨z,hz⟩ => h ⟨z,by rw [← square_index]; omega⟩)
  · rfl

lemma square_seven (x : ℤ) :
    x^2 % 7 = 0 ∨ x^2 % 7 = 1 ∨ x^2 % 7 = 2 ∨ x^2 % 7 = 4 := by
  rw [pow_two,Int.mul_emod]
  rcases (show x%7=0 ∨ x%7=1 ∨ x%7=2 ∨ x%7=3 ∨ x%7=4 ∨ x%7=5 ∨ x%7=6 by omega)
    with h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem euler_support (m : ℕ) (hm : m%7=3 ∨ m%7=5 ∨ m%7=6) :
    coeff m (X * F 24) = 0 := by
  apply euler_zero
  exact fun ⟨z,hz⟩ => by
    have h := square_seven (6*z-1)
    omega

lemma times49 : stretch 49 (by decide) (X*F 24) = X^49 * F (24*49) := by
  rw [map_mul, stretch_X, stretch_F 49 (by decide) 24 (by decide), Nat.mul_comm 49 24]

lemma square_seven_dvd (x : ℤ) (h : (7:ℤ) ∣ x^2) : 7 ∣ x := by
  have he := Int.emod_eq_zero_of_dvd h
  rw [pow_two,Int.mul_emod] at he
  rcases (show x%7=0 ∨ x%7=1 ∨ x%7=2 ∨ x%7=3 ∨ x%7=4 ∨ x%7=5 ∨ x%7=6 by omega)
    with h|h|h|h|h|h|h <;> rw [h] at he <;> norm_num at he
  omega

lemma sign_seven (k : ℤ) : (-1:ℤ)^(7*k-1).natAbs = -((-1:ℤ)^k.natAbs) := by
  rcases Nat.even_or_odd k.natAbs with h | h
  · rw [h.neg_one_pow, (show Odd (7*k-1).natAbs from Nat.odd_iff.mpr (by
      have := Nat.even_iff.mp h
      omega)).neg_one_pow]
  · rw [h.neg_one_pow, (show Even (7*k-1).natAbs from Nat.even_iff.mpr (by
      have := Nat.odd_iff.mp h
      omega)).neg_one_pow, neg_neg]


lemma sub_seven (n : ℕ) (z : ℤ) (h : ((7*n:ℕ):ℤ)=(6*z-1)^2) :
    ∃ k : ℤ, z=7*k-1 ∧ ((7*n:ℕ):ℤ)=49*(6*k-1)^2 := by
  have hd : (7:ℤ) ∣ (6*z-1) := square_seven_dvd _ (by rw [← h]; omega)
  obtain ⟨k,hk⟩ : ∃ k : ℤ, z = 7*k-1 := ⟨(z+1)/7, by omega⟩
  exact ⟨k,hk,by rw [h,hk]; ring⟩

theorem euler_seventh (n : ℕ) :
    coeff (7*n) (X*F 24)=coeff (7*n) (-(X^49*F (24*49))) := by
  rw [← times49,map_neg, coeff_stretch]
  by_cases h : ∃ z : ℤ, ((7*n:ℕ):ℤ)=(6*z-1)^2
  · rcases h with ⟨z,hz⟩
    obtain ⟨k,hk,he⟩ := sub_seven n z hz
    rw [euler_term _ z hz, if_pos (by omega),euler_term _ k (by omega),hk,sign_seven]
  · rw [euler_zero _ h]
    split_ifs with hd
    · rw [euler_zero _ (fun ⟨k,hk⟩ => h ⟨7*k-1, by
        rw [show (6*(7*k-1)-1)^2=49*(6*k-1)^2 by ring]
        omega⟩), neg_zero]
    · rw [neg_zero]
end
end MST87
