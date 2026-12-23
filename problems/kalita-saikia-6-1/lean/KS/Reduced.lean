import KS.Scale
import KS.Prod
import KS.Rep
import KS.Mix
namespace KS
noncomputable section
lemma da (n : ℕ) (g h : Series) : diff n (g+h) = diff n g + diff n h := by
  simp only [diff,cf,map_add]; ring
lemma ds (n : ℕ) (g h : Series) : diff n (g-h) = diff n g - diff n h := by
  simp only [diff,cf,map_sub]; ring
lemma dn (n c : ℕ) (g : Series) : diff n (c*g) = c * diff n g := by
  simp only [diff,Jacobi.coeff_num_mul]; ring
lemma d2 (n : ℕ) (g : Series) : diff n (2*g) = 2 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 2 g
lemma d4 (n : ℕ) (g : Series) : diff n (4*g) = 4 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 4 g
lemma d8 (n : ℕ) (g : Series) : diff n (8*g) = 8 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 8 g
lemma d12 (n : ℕ) (g : Series) : diff n (12*g) = 12 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 12 g
lemma d16 (n : ℕ) (g : Series) : diff n (16*g) = 16 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 16 g
lemma d32 (n : ℕ) (g : Series) : diff n (32*g) = 32 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 32 g
lemma d48 (n : ℕ) (g : Series) : diff n (48*g) = 48 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 48 g
lemma d64 (n : ℕ) (g : Series) : diff n (64*g) = 64 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 64 g
lemma d128 (n : ℕ) (g : Series) : diff n (128*g) = 128 * diff n g := by
  simpa only [Nat.cast_ofNat] using dn n 128 g
lemma du {n : ℕ} (h : Good n) : diff n 1 = 0 := by
  unfold Good at h
  simp [diff,cf,PowerSeries.coeff_one,show n≠0 by omega]
lemma dmod (n m : ℕ) {f g : Series} (h : (m : Series) ∣ f - g) :
    (m : ℤ) ∣ diff n f - diff n g := by
  obtain ⟨b,hb⟩ := h
  exact ⟨diff n b, by rw [← ds,hb,dn]⟩
lemma decomp (g : Series) (h : ∀ n, 2 ∣ cf n g) : (2 : Series) ∣ g := by
  choose f hf using h
  refine ⟨PowerSeries.mk f,?_⟩
  ext j
  have hh := hf j
  simp only [cf] at hh
  simp only [two_mul,map_add,PowerSeries.coeff_mk]
  omega

lemma dsq : (2:Series) ∣ D-S := by
  apply decomp
  intro n
  simpa [cf,D,S] using tau_sq n

lemma asq : (2:Series) ∣ A-S := by
  apply decomp
  intro n
  simp only [cf,map_sub,A,S,PowerSeries.coeff_mk,a]
  rcases Nat.even_or_odd n with h|h
  · rw [Even.neg_one_pow h,one_mul,sub_self]; exact dvd_zero _
  · rw [Odd.neg_one_pow h,neg_one_mul]
    omega

lemma cdEq : 2*C=A+D := by
  have x (n : ℕ) : 2 ∣ a n - sq n := by
    obtain ⟨u,hu⟩ := asq
    have hh := congrArg (cf n) hu
    simp only [cf,map_sub,map_add,A,S,PowerSeries.coeff_mk,two_mul] at hh
    omega
  ext j
  simp only [two_mul, C, A, D, map_add, PowerSeries.coeff_mk,c]
  have h := x j
  have t := tau_sq j
  omega

lemma evenE : (2:Series) ∣ D^2-L+D := by
  apply decomp
  intro n
  obtain ⟨b,_,he,_⟩ := Jacobi.expand_aux n
  have hY := Jacobi.Y_agree n n (le_refl n)
  have hW := Jacobi.W_agree n n (le_refl n)
  have h2 := (Jacobi.Y_agree n).pow 2 n (le_refl n)
  have eh := congrArg (cf n) he
  unfold cf at *
  simp only [map_add,map_sub,two_mul,hY,hW,h2] at eh
  simp only [map_add,map_sub]
  omega

lemma reduceF : ∃ W : Series, F = 1 + 2*A + 12*D - 8*L + 16*(C*S) + 32*W := by
  obtain ⟨u,hu⟩ := P_expand
  obtain ⟨v,hv⟩ := dsq
  obtain ⟨b,hb⟩ := evenE
  refine ⟨2*(1+2*A)*u + C*v + A*b,?_⟩
  rw [F_factor]
  linear_combination (1+2*A) * hu + 16*C*hv - 8*D*cdEq + 16*A*hb

lemma tau_even {n : ℕ} (h : Good n) : 2 ∣ tau n := by
  simpa [nsq n h] using tau_sq n

lemma base32 {n : ℕ} (h : Good n) : 32 ∣ diff n F := by
  have no : n%2=1 := by unfold Good at h; omega
  have ha : diff n A = 0 := by
    simp [diff,cf,A,a,Mix.sq_four,nsq n h]
  have hd : diff n D = 2 * tau n := by
    simp only [diff,cf,D,PowerSeries.coeff_mk,tau_mul4 n no]
    ring
  have hl : diff n L = 6 * sigma n := by
    simp only [diff,cf,L,PowerSeries.coeff_mk,sigma_mul4 n no]
    ring
  have hs := sigma_even no (tau_even h)
  have hm := mix_diff rep2 rep4 h
  obtain ⟨w,hw⟩ := reduceF
  rw [hw]
  simp only [da,ds,d2,d12,d8,d16,d32,ha,hd,hl,du h]
  omega
end
end KS
