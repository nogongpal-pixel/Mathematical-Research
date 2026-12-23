import KS.MixRows

namespace KS.Mix
open Finset

lemma c_odd (m : ℕ) (hm : m%2=1) : 2 ∣ (c (4*m)-c m) := by
  have h1 : Even (4*m) := Nat.even_iff.mpr (by omega)
  have h2 : Odd m := Nat.odd_iff.mpr hm
  have ht := tau_sq m
  rw [c,c,a,a,sq_four,h1.neg_one_pow,h2.neg_one_pow,tau_mul4 m hm,
    one_mul,neg_one_mul]
  omega

lemma c_even (g u : ℕ) (hg : g=2 ∨ g=4) (hu : u%2=1) :
    2 ∣ (c (4*(g*u))-c (g*u)-sq u) := by
  have h1 : Even (4*(g*u)) := Nat.even_iff.mpr (by omega)
  have h2 : Even (g*u) := by
    rcases hg with rfl|rfl <;> rw [Nat.even_iff] <;> omega
  have ht := tau_sq u
  rw [c,c,a,a,sq_four,h1.neg_one_pow,h2.neg_one_pow,one_mul]
  have h8 : tau (8*u) = 4*tau u := by simpa using tau_mul_pow_two 3 u hu
  have h16 : tau (16*u) = 5*tau u := by simpa using tau_mul_pow_two 4 u hu
  have ht2 : tau (2*u) = 2*tau u := by simpa using tau_mul_pow_two 1 u hu
  have ht4 := tau_mul4 u hu
  rw [← Nat.mul_assoc]
  rcases hg with rfl|rfl
  · norm_num
    omega
  · norm_num
    omega

lemma row_even (g N i : ℕ) (hg : (g=2 ∧ N%8=3) ∨ (g=4 ∧ N%8=5)) :
    2 ∣ ((if 0<i then c (4*(N-i^2))-c (N-i^2) else 0) - row g N i) := by
  by_cases hi : 0<i
  · rw [if_pos hi]
    by_cases hn : i^2 ≤ N
    · by_cases hj : i%2=1
      · have ho := odd_square i hj
        have hv : g ∣ N-i^2 ∧ ((N-i^2)/g)%2=1 := by
          rcases hg with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega
        have hc := c_even g ((N-i^2)/g) (by tauto) hv.2
        rw [Nat.mul_div_cancel' hv.1] at hc
        rw [row,if_pos ⟨hi,hn,hv.1⟩]
        exact hc
      · have hi' := sq2m i
        have ho : (N-i^2)%2=1 := by omega
        have hc := c_odd (N-i^2) ho
        have hn' : ¬g ∣ N-i^2 := by rcases hg with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega
        simp [row,hn',hc]
    · rw [Nat.sub_eq_zero_of_le (by omega : N≤i^2)]
      simp [row,hn]
  · simp [row,hi]

end KS.Mix
