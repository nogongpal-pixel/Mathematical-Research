import KS.Scale
import KS.Four
import KS.SquareCounts
import KS.Rep
import KS.Prod

namespace KS
open PowerSeries

private lemma sign_theta (n : ℕ) : cf n ((1+2*A)^4) = (-1)^n * cf n (T^4) := by
  have hA : A = PowerSeries.rescale (-1:ℤ) S := by
    ext i
    simp [A,S,a,PowerSeries.coeff_rescale]
  have he : 1+2*A = PowerSeries.rescale (-1:ℤ) T := by
    rw [T,map_add,map_one,map_mul,map_ofNat,hA]
  rw [he,← map_pow,cf,PowerSeries.coeff_rescale]

private lemma T_four {n : ℕ} (h : n%8=5) :
    32 ∣ cf n (T^4) - 8*tau n := by
  have hp : 2 ∣ cf n (S^4) := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul]
    exact par_cf (S^2) n (by intro j hj;omega)
  have he : T^4=1+8*S+24*S^2+32*S^3+16*S^4 := by
    unfold T
    ring
  have hn : n ≠ 0 := by omega
  have hs : cf n S=0 := by
    rw [cf,S,PowerSeries.coeff_mk]
    exact nsq n (Or.inr h)
  have h8 (f : Series) : cf n (8*f) = 8 * cf n f := by
    simpa only [Nat.cast_ofNat] using Jacobi.coeff_num_mul n 8 f
  have h16 (f : Series) : cf n (16*f) = 16 * cf n f := by
    simpa only [Nat.cast_ofNat] using Jacobi.coeff_num_mul n 16 f
  have h24 (f : Series) : cf n (24*f) = 24 * cf n f := by
    simpa only [Nat.cast_ofNat] using Jacobi.coeff_num_mul n 24 f
  have h32 (f : Series) : cf n (32*f) = 32 * cf n f := by
    simpa only [Nat.cast_ofNat] using Jacobi.coeff_num_mul n 32 f
  have hr := rep4 h
  have hc : cf n (1:Series)=0 := by simp [cf,hn]
  have ha (f g : Series) : cf n (f+g) = cf n f + cf n g := map_add (PowerSeries.coeff n) f g
  rw [he, ha, ha, ha, ha, hc, h8, h24, h32, h16, hs, sq2_five h]
  omega

/-- The signed four-square contribution at the two compared indices. -/
theorem theta_diff {n : ℕ} (h : n%8=5) :
    128 ∣ (diff n ((1+2*A)^4) - 32*tau n) := by
  have ht := T_four h
  have he : Even (4*n) := Nat.even_iff.mpr (by omega)
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  rw [diff,sign_theta,sign_theta,he.neg_one_pow,ho.neg_one_pow,
    Had.four n (by omega),one_mul,neg_one_mul]
  omega

end KS
