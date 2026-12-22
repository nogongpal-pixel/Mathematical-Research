import Four.GSDefs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! From fourth-order cyclotomic divisibility to the ordinary prime congruence. -/
namespace Four.GS
open Polynomial

/-- Clear the denominator in the integral polynomial ring before specializing.
The reduced rational-function denominator need not be integral. -/
theorem prime_dvd {n : ℕ} (hp : n.Prime) {f : RatFunc ℚ} {z : ℚ}
    (h : PairAtOne n f z) (hf : (cyclotomic n ℚ)^4 ∣ f.num) : (n:ℤ)^4 ∣ z.num := by
  obtain ⟨A, B, hb, hq, hz⟩ := h
  have hB : B.map (Int.castRingHom ℚ) ≠ 0 :=
    fun he => hb (by simp [Polynomial.map_injective (Int.castRingHom ℚ)
      Int.cast_injective (he.trans (Polynomial.map_zero _).symm)])
  have hdiv : (cyclotomic n ℚ)^4 ∣ A.map (Int.castRingHom ℚ) :=
    hf.trans (((eq_div_iff (RatFunc.algebraMap_ne_zero hB)).mpr hq).symm ▸
      RatFunc.num_div_dvd (A.map (Int.castRingHom ℚ)) hB)
  have hZ : (cyclotomic n ℤ)^4 ∣ A :=
    (map_dvd_map (Int.castRingHom ℚ) Int.cast_injective ((cyclotomic.monic n ℤ).pow 4)).mp
      (by simpa only [Polynomial.map_pow, map_cyclotomic] using hdiv)
  letI : Fact n.Prime := ⟨hp⟩
  have hA : (n:ℤ)^4 ∣ A.eval 1 := by
    simpa only [eval_pow, eval_one_cyclotomic_prime] using
      (show ((cyclotomic n ℤ)^4).eval 1 ∣ A.eval 1 from (evalRingHom 1).map_dvd hZ)
  have he : z.num * B.eval 1 = A.eval 1 * z.den := by
    exact_mod_cast (div_eq_iff ((Nat.cast_ne_zero (R := ℚ)).mpr (Rat.den_ne_zero z))).mp
      ((div_mul_eq_mul_div (z.num:ℚ) (z.den:ℚ) (↑(B.eval 1):ℚ)).symm.trans
        (congrArg (· * (↑(B.eval 1):ℚ)) (Rat.num_div_den z) |>.trans hz))
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right 4 hb
    (he.symm ▸ dvd_mul_of_dvd_left hA (z.den : ℤ))

end Four.GS
