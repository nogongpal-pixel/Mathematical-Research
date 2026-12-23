import KS.Comb
import KS.Reduced

/-! Extending the fourth-power congruence to all multiples of four. -/
namespace KS

private lemma fourth_form :
    ∃ B Z : Series, F^4 = 1 + 8*B ∧ B = A + A^2 + 2*Z := by
  obtain ⟨W,hW⟩ := reduceF
  let V := 3*D - 2*L + 4*(C*S) + 8*W
  let X := A + 2*V
  have hF : F = 1+2*X := by
    rw [hW]
    unfold X V
    ring
  refine ⟨X + 3*X^2 + 4*X^3 + 2*X^4,
    V + 2*A*V + 2*V^2 + X^2 + 2*X^3 + X^4, ?_, ?_⟩
  · rw [hF]
    ring
  · have he : X^2 = A^2 + 4*A*V + 4*V^2 := by unfold X; ring
    have ex : X = A + 2*V := rfl
    linear_combination he + ex

private lemma fourth_aux {n : ℕ} (h : n%8=5) {B Z : Series}
    (hb : B=A+A^2+2*Z) : 2 ∣ diff n (B^2) := by
  have hA : cf n A = 0 := by simp [cf,A,a,nsq n (.inr h)]
  have ha : cf (2*n) A = 0 := by
    have he : (2*n).sqrt^2 ≠ 2*n := by
      have ht := mix_sq_mod8 (2*n).sqrt
      omega
    simp [cf,A,a,sq,he]
  have he : 2 ∣ cf (2*n) (A^2) := by
    refine par_cf A _ fun j hj => ?_
    rw [show j=n by omega,hA]
    exact dvd_zero _
  have hb' : 2 ∣ cf (2*n) B := by
    rw [hb,show (2:Series)*Z = Z+Z from two_mul _]
    unfold cf at ha he ⊢
    simp only [map_add, ha]
    omega
  have h₁ := par_cf B n (by intro j hj; omega)
  have h₂ : 2 ∣ cf (4*n) (B^2) := by
    refine par_cf B _ fun j hj => ?_
    rw [show j = 2*n by omega]
    exact hb'
  exact dvd_sub h₂ h₁

/-- No restriction on the parity of the quotient k / 4 is needed. -/
theorem lift128 {n k : ℕ} (h : n%8=5) (hk : 4 ∣ k) (h4 : 128 ∣ diff n (F^4)) :
    128 ∣ diff n (F^k) := by
  obtain ⟨B,Z,e,hb⟩ := fourth_form
  obtain ⟨u,rfl⟩ := hk
  have hd : diff n 1 = 0 := du (.inr h)
  rw [e, da, hd, zero_add, d8] at h4
  have hsq := fourth_aux h hb
  have he : (128:ℤ) ∣ diff n ((1+8*B)^u) -
      diff n (1+8*(u:Series)*B+64*(u.choose 2:Series)*B^2) := by
    simpa only [Nat.cast_ofNat] using dmod n 128 (expand128 u B)
  rw [pow_mul,e]
  refine (dvd_sub_left ?_).mp he
  rw [da,da,hd,zero_add,mul_assoc,mul_assoc,d8,d64,dn,dn]
  apply dvd_add
  · rw [mul_left_comm]
    exact dvd_mul_of_dvd_right h4 _
  · obtain ⟨v,hv⟩ := hsq
    exact ⟨(u.choose 2:ℤ)*v, by rw [hv];ring⟩

end KS
