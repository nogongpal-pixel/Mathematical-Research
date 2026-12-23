import KS.MixRows

namespace KS.Mix
open Finset

def tri (N i j y : ℕ) : ℤ :=
  if i%2=1 ∧ j%2=1 ∧ 0<y ∧ i^2+j^2+2*y^2=4*N then 1 else 0

def pair (N i y : ℕ) : ℤ :=
  if i%2=1 ∧ y%2=1 ∧ i^2+y^2=2*N then 1 else 0

lemma tri_symm (N i j y : ℕ) : tri N i j y = tri N j i y := by
  unfold tri
  split_ifs <;> omega

lemma pair_symm (N i y : ℕ) : pair N i y = pair N y i := by
  unfold pair
  split_ifs <;> omega

lemma tri_diag (N i y : ℕ) : tri N i i y = pair N i y := by
  have hi := sq2m i
  have hy := sq2m y
  unfold tri pair
  split_ifs <;> omega

lemma tri_even (M : ℕ) {N : ℕ} (h : Good N) :
    2 ∣ ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), ∑ y ∈ range (M+1), tri N i j y := by
  let s := range (M+1)
  have h1 := sum_diag s (fun i j => ∑ y ∈ s, tri N i j y)
    (fun i j => sum_congr rfl fun y _ => tri_symm N i j y)
  have h2 := sum_diag s (pair N) (pair_symm N)
  have h3 : (∑ i ∈ s, pair N i i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have hi := mix_sq_mod8 i
    unfold Good at h
    unfold pair
    apply if_neg
    omega
  simp only [tri_diag] at h1
  rw [h3] at h2
  change 2 ∣ ∑ i ∈ s, ∑ j ∈ s, ∑ y ∈ s, tri N i j y
  omega

lemma odd_tri (N i : ℕ) (hi : i%2=1) :
    R 2 (4*N-i^2) = ∑ j ∈ range (4*N+1), ∑ y ∈ range (4*N+1), tri N i j y := by
  have h1 := odd_square i hi
  rw [R_expand 2 _ (4*N) (by decide) (by omega)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  have hj := sq2m j
  have hi' : 0 < y → 0 < y^2 := fun hp => pow_pos hp _
  unfold cell tri
  split_ifs <;> omega

lemma odd_c (h2 : ∀ {m:ℕ}, m%8=3 → 4 ∣ (2*R 2 m - tau m))
    {N : ℕ} (h : Good N) :
    2 ∣ ∑ i ∈ range (4*N+1), if i%2=1 then c (4*N-i^2) else 0 := by
  have he := tri_even (4*N) h
  apply (dvd_sub_left he).mp
  rw [← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  by_cases hi : i%2=1
  · rw [if_pos hi, ← odd_tri N i hi]
    by_cases hn : i^2 ≤ 4*N
    · have hi' := odd_square i hi
      have hN : (4*N-i^2)%8=3 := by unfold Good at h;omega
      have hs : sq (4*N-i^2)=0 := by
        have ht := mix_sq_mod8 ((4*N-i^2).sqrt)
        rw [sq,if_neg (by omega)]
      have hg := h2 hN
      rw [c, a, hs, mul_zero, zero_add]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : 4*N ≤ i^2)]
      simp [c,a,sq,tau,R]
  · rw [if_neg hi]
    simp [tri,hi]

end KS.Mix
