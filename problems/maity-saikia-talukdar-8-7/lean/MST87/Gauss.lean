import MST87.Stretch

namespace MST87
noncomputable section
open PowerSeries Finset KS.Jacobi
open scoped Classical

private lemma gauss_factor (i : ℕ) :
    thetaFactor (i+1) * (1 - q^(2*(i+1))) = (1-q^(1*(i+1)))^2 := by
  rw [thetaFactor, plusGeo, one_mul, mul_assoc, mul_assoc, mul_comm (geo _),
    geo_mul (by omega), mul_one, sq]

private lemma gauss_finite (n : ℕ) :
    (∏ i ∈ range n, thetaFactor (i+1)) * f n 2 = f n 1 ^ 2 := by
  simp only [f, ← prod_mul_distrib, gauss_factor, prod_pow]

private lemma f_agree (d : ℕ) (hd : 0 < d) (n : ℕ) :
    Agree n (f n d) (F d) :=
  fun _ h => (F_stable hd h).symm

theorem gauss_basic : (1 + 2*KS.A) * F 2 = F 1 ^ 2 := by
  ext n
  exact (((theta_agree n).mul (f_agree 2 (by decide) n)) n (le_refl n)).symm.trans
    ((congrArg (coeff n) (gauss_finite n)).trans
      ((f_agree 1 (by decide) n).pow 2 n (le_refl n)))

private lemma index_iff (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (∃ m : ℕ, n = d * (m+1)^2) ↔ d ∣ n ∧ 0 < n/d ∧ (n/d).sqrt ^ 2 = n/d := by
  constructor
  · rintro ⟨m, rfl⟩
    simp [Nat.mul_div_cancel_left _ hd, Nat.sqrt_eq']
  · rintro ⟨hdvd, hp, he⟩
    exact ⟨(n/d).sqrt - 1, by rw [Nat.sub_add_cancel (Nat.sqrt_pos.mpr hp), he, Nat.mul_div_cancel' hdvd]⟩

theorem stretch_KS (d : ℕ) (hd : 0 < d) : stretch d hd (1 + 2*KS.A) = theta d := by
  rw [map_add, map_one, map_mul, map_ofNat, theta]
  congr 2
  ext n
  simp only [coeff_stretch, KS.A, coeff_mk, KS.a, KS.sq, index_iff d hd, mul_ite, mul_one, mul_zero,
    ite_and]

theorem gauss (d : ℕ) (hd : 0 < d) : theta d * F (2*d) = F d ^ 2 := by
  simpa only [map_mul, stretch_KS, stretch_F d hd 2 (by decide), stretch_F d hd 1 (by decide),
    Nat.mul_one, Nat.mul_comm d 2, map_pow] using congrArg (stretch d hd) gauss_basic
end
end MST87
