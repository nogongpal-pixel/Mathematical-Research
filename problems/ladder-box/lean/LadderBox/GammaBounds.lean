import LadderBox.GammaDominance

noncomputable section
namespace LadderBox

open MeasureTheory Real Finset
variable {ι κ : Type*} [Fintype ι]

/-- Absorb all the variable exponents into two fixed Gamma exponents. -/
theorem gamma_exponent_pair {a b d s x : ℝ} (hx : 0 < x) (ha : |a| ≤ b) (hd : b + s ≤ d) :
    x ^ a * exp (s * |log x|) ≤ x ^ d + x ^ (-d) :=
  calc
    _ = exp (log x * a + s * |log x|) := by rw [rpow_def_of_pos hx, exp_add]
    _ ≤ exp |log x * d| :=
      exp_le_exp.mpr <| calc
        _ ≤ |log x * a| + s * |log x| := add_le_add_right (le_abs_self _) _
        _ = |log x| * (|a| + s) := by rw [abs_mul, mul_add, mul_comm s]
        _ ≤ |log x| * |d| := mul_le_mul_of_nonneg_left
          (((add_le_add_right ha s).trans hd).trans (le_abs_self _)) (abs_nonneg _)
        _ = _ := (abs_mul _ _).symm
    _ ≤ _ := by simpa only [rpow_def_of_pos hx, mul_neg] using exp_abs_le (log x * d)

theorem gamma_guard_le {a b d s δ x : ℝ} (hx : 0 < x) (ha : |a| ≤ b)
    (hδ : 0 < δ) (hd : b + s + δ ≤ d) (m : ℕ) :
    exp (s * |log x|) * (gammaFactor a x * |log x| ^ m) ≤ gammaGuard d δ m x :=
  have hf : 0 ≤ gammaFactor a x := mul_nonneg (exp_pos _).le (rpow_nonneg hx.le _)
  calc
    _ ≤ exp (s * |log x|) *
        (gammaFactor a x * ((m.factorial : ℝ) / δ ^ m * exp (δ * |log x|))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (log_power_guard x hδ m) hf) (exp_pos _).le
    _ = ((m.factorial : ℝ) / δ ^ m) *
        (exp (-x) * (x ^ a * exp ((s + δ) * |log x|))) := by
      simp only [gammaFactor, add_mul, exp_add, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ ((m.factorial : ℝ) / δ ^ m) * (exp (-x) * (x ^ d + x ^ (-d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (gamma_exponent_pair hx ha (by simpa only [add_assoc] using hd)) (exp_pos _).le)
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ.le _))
    _ = _ := by rw [gammaGuard, gammaFactor, gammaFactor, mul_add (exp (-x))]

theorem gammaBudget_rpow {t : ι → ℝ} {C K r R : ℝ}
    (hK : 0 ≤ K) (hC : 1 + K ≤ C * exp (2 * gammaLogSize t))
    (hr : 0 ≤ r) (hR : r ≤ R) :
    (1 + K) ^ r ≤ C ^ R * ∏ i, exp (2 * R * |log (t i)|) :=
  have h1 : 1 ≤ 1 + K := le_add_of_nonneg_right hK
  have hC' : 0 < C := pos_of_mul_pos_left (zero_lt_one.trans_le (h1.trans hC)) (exp_pos _).le
  calc
    _ ≤ (1 + K) ^ R := rpow_le_rpow_of_exponent_le h1 hR
    _ ≤ (C * exp (2 * gammaLogSize t)) ^ R :=
      rpow_le_rpow (zero_le_one.trans h1) hC (hr.trans hR)
    _ = _ := by rw [mul_rpow hC'.le (exp_pos _).le, ← exp_mul,
      mul_right_comm 2 (gammaLogSize t) R, gammaLogSize, mul_sum, exp_sum]

/-- Uniform real bound for shape perturbations and any fixed log powers. -/
theorem gamma_dominated {t : ι → ℝ} (ht : ∀ i, 0 < t i)
    {a : ι → ℝ} {b C K r R d δ : ℝ} (m : ι → ℕ)
    (ha : ∀ i, |a i| ≤ b) (hK : 0 ≤ K)
    (hC : 1 + K ≤ C * exp (2 * gammaLogSize t))
    (hr : 0 ≤ r) (hR : r ≤ R) (hδ : 0 < δ) (hd : b + 2 * R + δ ≤ d) :
    (1 + K) ^ r * ∏ i, (gammaFactor (a i) (t i) * |log (t i)| ^ m i) ≤
      gammaEnvelope C R d δ m t :=
  have hC' : 0 < C := pos_of_mul_pos_left
    ((add_pos_of_pos_of_nonneg zero_lt_one hK).trans_le hC) (exp_pos _).le
  have hn : ∀ i, 0 ≤ gammaFactor (a i) (t i) * |log (t i)| ^ m i :=
    fun i => mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (ht i).le _))
      (pow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ (C ^ R * ∏ i, exp (2 * R * |log (t i)|)) *
        ∏ i, (gammaFactor (a i) (t i) * |log (t i)| ^ m i) :=
      mul_le_mul_of_nonneg_right (gammaBudget_rpow hK hC hr hR)
        (prod_nonneg fun i _ => hn i)
    _ = C ^ R * ∏ i, exp (2 * R * |log (t i)|) *
        (gammaFactor (a i) (t i) * |log (t i)| ^ m i) := by rw [mul_assoc, ← prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (prod_le_prod
      (fun i _ => mul_nonneg (exp_pos _).le (hn i))
      (fun i _ => gamma_guard_le (ht i) (ha i) hδ hd (m i))) (rpow_nonneg hC'.le _)


/-- The unnormalized joint Gamma density with complex linear shifts. -/
def shiftedGamma (β : ι → ℝ) (q : ℂ) (t : ι → ℝ) : ℂ :=
  ∏ i, Complex.exp (-(t i : ℂ) + (β i : ℂ) * q * (Real.log (t i) : ℂ))


theorem shiftedGamma_norm {t : ι → ℝ} (ht : ∀ i, 0 < t i) (β : ι → ℝ) (q : ℂ) :
    ‖shiftedGamma β q t‖ = ∏ i, gammaFactor (β i * q.re) (t i) :=
  (norm_prod _ _).trans (prod_congr rfl fun i _ => by
    simp only [Complex.norm_exp, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      gammaFactor, rpow_def_of_pos (ht i), exp_add, mul_comm (log (t i))])

theorem gammaShift_le {β b R : ℝ} (hβ : |β| ≤ b) {q : ℂ} (hq : ‖q‖ ≤ R) :
    |β * q.re| ≤ b * R :=
  (abs_mul _ _).le.trans (mul_le_mul hβ ((Complex.abs_re_le_norm q).trans hq)
    (abs_nonneg _) ((abs_nonneg _).trans hβ))

theorem shiftedGamma_dominated {t : ι → ℝ} (ht : ∀ i, 0 < t i)
    {β : ι → ℝ} {q : ℂ} {R b C K r H d δ : ℝ}
    (hβ : ∀ i, |β i| ≤ b) (hq : ‖q‖ ≤ R)
    (hK : 0 ≤ K) (hC : 1 + K ≤ C * exp (2 * gammaLogSize t))
    (hr : 0 ≤ r) (hH : r ≤ H) (hδ : 0 < δ) (hd : b * R + 2 * H + δ ≤ d) :
    ‖shiftedGamma β q t‖ * (1 + K) ^ r ≤ gammaEnvelope C H d δ (fun _ => 0) t := by
  simpa only [shiftedGamma_norm ht, pow_zero, mul_one, mul_comm] using
    (gamma_dominated ht (fun _ => 0) (fun i => gammaShift_le (hβ i) hq) hK hC hr hH hδ hd)

end LadderBox
end

