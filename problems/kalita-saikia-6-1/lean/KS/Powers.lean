import KS.Comb
import KS.Reduced
import KS.SquareCounts
import KS.Theta
import KS.Quartic

namespace KS
noncomputable section

lemma base128 {n : ℕ} (h : n%8=5) : 128 ∣ diff n (F^4) := by
  have no : n%2=1 := by omega
  have hd : diff n D = 2 * tau n := by
    simp only [diff,cf,D,PowerSeries.coeff_mk,tau_mul4 n no]
    ring
  have hl : diff n L = 6 * sigma n := by
    simp only [diff,cf,L,PowerSeries.coeff_mk,sigma_mul4 n no]
    ring
  have hq := dmod n 128 quartic
  have ht := theta_diff h
  have hs := sigma_even no (tau_even (Or.inr h))
  simp only [Nat.cast_ofNat,ds,da,d48,d32,hd,hl] at hq
  omega

/-- X=(F-1)/2 is congruent to -A modulo four. -/
lemma normF : ∃ X : Series, F = 1+2*X ∧
    (8:Series) ∣ X^2-A^2 ∧ (4:Series) ∣ X^3-(-A^3) ∧ (2:Series) ∣ X^4-A^4 := by
  obtain ⟨w,hw⟩ := reduceF
  let y := C + D - L + 2*(C*S) + 4*w
  refine ⟨4*y-A, ?_, ⟨2*y^2-y*A,by ring⟩,
    ⟨16*y^3-12*y^2*A+3*y*A^2,by ring⟩,
    ⟨128*y^4-128*y^3*A+48*y^2*A^2-8*y*A^3,by ring⟩⟩
  dsimp only [y]
  rw [hw]
  linear_combination -4*cdEq

lemma apows {n : ℕ} (h : Good n) :
    diff n (A^2) = 2 * cf n (S^2) ∧
    diff n (A^3) = 2 * cf n (S^3) ∧ 2 ∣ diff n (A^4) := by
  have h1 : (-1:ℤ)^n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by unfold Good at h; omega))
  have h4 : (-1:ℤ)^(4*n) = 1 := by rw [pow_mul]; norm_num
  have hu : 2 ∣ cf n (S^4) := by
    rw [show S^4 = (S^2)^2 by ring]
    apply par_cf
    intro j hj
    unfold Good at h
    omega
  have hv : 2 ∣ cf (4*n) (S^4) := by
    rw [show S^4 = (S^2)^2 by ring]
    apply par_cf
    intro j hj
    apply par_cf
    intro i hi
    rw [show i=n by omega]
    simp [cf,S,nsq n h]
  simp only [diff,signed_coeff,h1,h4,scaled2,scaled3]
  omega

/-- A collapsed binomial expansion after taking the coefficient difference. -/
lemma split32 (k : ℕ) {n : ℕ} (h : Good n) :
    32 ∣ diff n (F^k) - (8 * (k.choose 2 : ℤ) * cf n (S^2) -
      16 * (k.choose 3 : ℤ) * cf n (S^3)) := by
  obtain ⟨X,hF,hx2,hx3,hx4⟩ := normF
  have e := expand32 k X
  rw [← hF] at e
  have a1 := base32 h
  rw [hF,da,du h,zero_add,d2] at a1
  have a2 := dmod n 8 hx2
  have a3 := dmod n 4 hx3
  have a4 := dmod n 2 hx4
  obtain ⟨u2,u3,u4⟩ := apows h
  have neg : diff n (-(A^3)) = -diff n (A^3) := by simp [diff,cf]; ring
  simp only [Nat.cast_ofNat,u2] at a2
  simp only [Nat.cast_ofNat,neg,u3] at a3
  simp only [Nat.cast_ofNat] at a4
  have u := dmod n 32 e
  simp only [Nat.cast_ofNat,mul_assoc,da,d2,d4,d8,d16,dn,du h] at u
  obtain ⟨b1,h1⟩ := a1
  obtain ⟨b2,h2⟩ := a2
  obtain ⟨b3,h3⟩ := a3
  obtain ⟨b4,h4⟩ : 2 ∣ diff n (X^4) := by omega
  obtain ⟨b,hb⟩ := u
  refine ⟨b+k*b1+k.choose 2*b2+k.choose 3*b3+k.choose 4*b4,?_⟩
  linear_combination hb + (k:ℤ)*h1 + 4*(k.choose 2:ℤ)*h2 + 8*(k.choose 3:ℤ)*h3 +
    16*(k.choose 4:ℤ)*h4

end
end KS
