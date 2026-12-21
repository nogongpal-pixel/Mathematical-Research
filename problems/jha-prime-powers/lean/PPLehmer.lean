/- Adapted for Lean 4.24 from google-deepmind/formal-papers, commit
7f25530861ff70bbdf0eaaf1e2710275dd63c378, Apache License 2.0.
Changes include import selection and compatibility with mathlib 4.24. -/
import PPWolstenholme

namespace NumberTheory
/-- The rational Fermat quotient $Q_p(a) = \frac{a^{p - 1} - 1}{p} \in \mathbb{Q}$. -/
def fermatQuotientRat (p : ℕ) (a : ℤ) : ℚ :=
  ((a : ℚ) ^ (p - 1) - 1) / (p : ℚ)

/-- Definitional unfolding of `NumberTheory.fermatQuotientRat`. -/
theorem fermatQuotientRat_def (p : ℕ) (a : ℤ) :
    fermatQuotientRat p a = ((a : ℚ) ^ (p - 1) - 1) / (p : ℚ) :=
  rfl

/-- Simp evaluation of `NumberTheory.fermatQuotientRat`. -/
@[simp]
theorem fermatQuotientRat_apply (p : ℕ) (a : ℤ) :
    fermatQuotientRat p a = ((a : ℚ) ^ (p - 1) - 1) / (p : ℚ) :=
  rfl

/-- **Lehmer's Fermat-quotient congruence**: for every odd prime $p > 2$ and $n = (p - 1) / 2$,
$$Q_p(2) \equiv -\frac{1}{2} H_n + \frac{1}{8} p H_n^2 \pmod{p^2}.$$ -/
theorem fermatQuotientRat_two_modEq_harmonic {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 2) (fermatQuotientRat p 2)
      (-(1 / 2 : ℚ) * harmonic ((p - 1) / 2) +
        (1 / 8 : ℚ) * (p : ℚ) * harmonic ((p - 1) / 2) ^ 2) := by
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hQInt : Rat.IsModIntegral (p ^ 2) (fermatQuotientRat p 2) := by
    have hFermat : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
      have hZMod : ((2 : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (by
        intro h0
        have hDvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
        have := Nat.le_of_dvd (by omega) hDvd; omega)
      rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
      push_cast; rw [hZMod, sub_self]
    obtain ⟨q, hq⟩ := hFermat
    have hEq : fermatQuotientRat p 2 = (q : ℚ) := by
      rw [fermatQuotientRat_def]
      have hQCast : (((2 : ℤ) : ℚ) ^ (p - 1) - 1) = (p : ℚ) * (q : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) hq
        push_cast at this ⊢
        exact this
      rw [hQCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    rw [hEq]
    exact Rat.isModIntegral_intCast (p ^ 2) q
  have hRHSInt : Rat.IsModIntegral (p ^ 2)
      (-(1 / 2 : ℚ) * harmonic ((p - 1) / 2) +
        (1 / 8 : ℚ) * (p : ℚ) * harmonic ((p - 1) / 2) ^ 2) := by
    have hHn : Rat.IsModIntegral (p ^ 2) (harmonic ((p - 1) / 2)) :=
      (isModIntegral_harmonic_of_lt hp.out (by omega)).pow_right 2
    have hHalf : Rat.IsModIntegral (p ^ 2) (-(1 / 2 : ℚ)) :=
      (Rat.isModIntegral_div_two_pow (M := p ^ 2) (k := 1) (-1) (hCop2.pow_right 2)).congr
        (by norm_num)
    have hEighth : Rat.IsModIntegral (p ^ 2) (1 / 8 : ℚ) :=
      (Rat.isModIntegral_div_two_pow (M := p ^ 2) (k := 3) 1 (hCop2.pow_right 2)).congr
        (by norm_num)
    exact (hHalf.mul hHn).add ((hEighth.mul (Rat.isModIntegral_natCast _ p)).mul (hHn.pow 2))
  refine Rat.QModEq.cancel_natCast_modulus hp.out.ne_zero hQInt hRHSInt ?_
  have hpQ : (p : ℚ) * fermatQuotientRat p 2 = (2 : ℚ) ^ (p - 1) - 1 := by
    rw [fermatQuotientRat_def]; push_cast
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [show p * p ^ 2 = p ^ 3 by ring]
  exact ((two_pow_pred_prime_modEq_harmonic hp2).sub (Rat.QModEq.refl (p ^ 3) 1)).congr
    hpQ.symm (by ring)

/-- **Lehmer's inverted harmonic congruence**: for every odd prime $p > 2$ and $n = (p - 1) / 2$,
$$H_n \equiv -2 Q_p(2) + p Q_p(2)^2 \pmod{p^2}.$$ -/
theorem harmonic_half_pred_prime_modEq_fermatQuotient {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 2) (harmonic ((p - 1) / 2))
      (-2 * fermatQuotientRat p 2 + (p : ℚ) * fermatQuotientRat p 2 ^ 2) := by
  set n := (p - 1) / 2
  set Q := fermatQuotientRat p 2
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hQMod2 := fermatQuotientRat_two_modEq_harmonic hp2
  have hHnInt : Rat.IsModIntegral p (harmonic n) :=
    isModIntegral_harmonic_of_lt hp.out (by omega)
  have hHalfNegP : Rat.IsModIntegral p (-(1 / 2 : ℚ)) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 1) (-1) hCop2).congr (by norm_num)
  have hEighthP : Rat.IsModIntegral p (1 / 8 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 3) 1 hCop2).congr (by norm_num)
  have hQMod1 : Rat.QModEq p Q (-(1 / 2 : ℚ) * harmonic n) := by
    refine (hQMod2.of_dvd (dvd_pow_self p two_ne_zero)).trans ?_
    have hTail : Rat.QModEq p ((p : ℚ) ^ 1 * ((1 / 8 : ℚ) * harmonic n ^ 2)) 0 := by
      have hT1 := Rat.qModEq_mul_prime_pow_zero (p := p) (hEighthP.mul (hHnInt.pow 2))
        (k := 1) (m := 1) (le_refl 1)
      rwa [pow_one] at hT1
    exact ((Rat.QModEq.refl p (-(1 / 2 : ℚ) * harmonic n)).add hTail).congr (by ring) (by ring)
  have hQIntP : Rat.IsModIntegral p Q := hQMod1.isModIntegral_left (hHalfNegP.mul hHnInt)
  have hQSqMod1 : Rat.QModEq p (Q ^ 2) ((1 / 4 : ℚ) * harmonic n ^ 2) :=
    (hQMod1.pow hQIntP 2).congr rfl (by ring)
  have hpQSq : Rat.QModEq (p ^ 2) ((p : ℚ) * Q ^ 2) ((1 / 4 : ℚ) * (p : ℚ) * harmonic n ^ 2) := by
    have hQSq1 : Rat.QModEq (p ^ 1) (Q ^ 2) ((1 / 4 : ℚ) * harmonic n ^ 2) := by rwa [pow_one]
    exact (hQSq1.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1)).congr (by ring) (by ring)
  have hNeg2Q := hQMod2.mul_left ((Rat.isModIntegral_natCast (p ^ 2) 2).neg)
  exact ((hNeg2Q.add hpQSq).congr (by ring) (by dsimp only [n]; ring)).symm



end NumberTheory

