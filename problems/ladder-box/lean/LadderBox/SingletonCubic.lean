import LadderBox.FaceDerivative

/-!
# The cubic term of a one-gap face

Put the entire tilt inside the integral before differentiating. A single
gap then gives the difference of two exponentials of linear functions.
This yields a real, absolutely integrable formula for its cubic coefficient.
-/

noncomputable section
namespace LadderBox.OrderedGaps

open MeasureTheory Finset

variable {n k p : ℕ} {x : ℝ}

def tiltScore (n k : ℕ) (x : ℝ) :=
  (2 * (k : ℝ) - n) * Real.log x - n * Real.eulerMascheroniConstant

def gammaScore {κ : Type*} [Fintype κ] (β t : κ → ℝ) :=
  ∑ i, β i * Real.log (t i)

def singleSumLog (k p : ℕ) (x : ℝ) (a : Gap n) (w : Domain n) :=
  ∑ i, Real.log (faceRatio k p x w i {a})

def singletonCubic (k p : ℕ) (x : ℝ) (a : Gap n) (w : Domain n) : ℝ :=
  (∏ i, Real.exp (-w.1 i)) * ((w.2 a)⁻¹ *
    ((tiltScore n k x + gammaScore (sectorShift n k) w.1 +
      gapRate n k p a * Real.log (w.2 a)) * singleSumLog k p x a w -
      singleSumLog k p x a w ^ 2))

theorem tilt_eq_exp_score (n k : ℕ) (x : ℝ) (q : ℂ) :
    tilt n k x q = Complex.exp (q * (tiltScore n k x : ℂ)) := by
  unfold tilt tiltScore
  push_cast
  congr 1
  ring

theorem shiftedGamma_eq_exp_score {κ : Type*} [Fintype κ] (β t : κ → ℝ) (q : ℂ) :
    shiftedGamma β q t =
      ((∏ i, Real.exp (-t i) : ℝ) : ℂ) * Complex.exp (q * (gammaScore β t : ℂ)) := by
  rw [shiftedGamma, gammaScore, Complex.ofReal_prod, Complex.ofReal_sum,
    mul_sum, Complex.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_mul]
  congr 1
  ring

private theorem gap_eq_exp_score (r : ℝ) {y : ℝ} (hy : 0 < y) (q : ℂ) :
    Complex.exp (((r : ℂ) * q - 1) * (Real.log y : ℂ)) =
      ((y⁻¹ : ℝ) : ℂ) * Complex.exp (q * ((r * Real.log y : ℝ) : ℂ)) := by
  rw [show ((r : ℂ) * q - 1) * (Real.log y : ℂ) =
       -(Real.log y : ℂ) + q * ((r * Real.log y : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hy,
    Complex.ofReal_inv]

private theorem cubic_scalar (c A L : ℂ) :
    deriv (deriv (fun z : ℂ => c *
      (Complex.exp (z * (A - 2 * L)) - Complex.exp (z * A)))) 0 =
      -4 * (c * (A * L - L ^ 2)) := by
  have hd (z a : ℂ) :
      HasDerivAt (fun q => Complex.exp (q * a)) (Complex.exp (z * a) * a) z := by
    simpa using ((hasDerivAt_id' z).mul_const a).cexp
  have he : deriv (fun z : ℂ => c *
      (Complex.exp (z * (A - 2 * L)) - Complex.exp (z * A))) =
      fun z => c * (Complex.exp (z * (A - 2 * L)) * (A - 2 * L) -
        Complex.exp (z * A) * A) :=
    funext fun z => (((hd z (A - 2 * L)).sub (hd z A)).const_mul c).deriv
  rw [he]
  refine (((((hd 0 (A - 2 * L)).mul_const (A - 2 * L)).sub
    ((hd 0 A).mul_const A)).const_mul c).deriv).trans ?_
  simp only [zero_mul, Complex.exp_zero]
  ring

private theorem tilted_bounds (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (a : Gap n) :
    ∃ R B, 0 < R ∧ DiskBounds (ladderMeasure (Option (Fin n)) (Gap n))
      (fun z w => tilt n k x z * integrand k p x {a} z w) 0 R B := by
  obtain ⟨R, B, hR, h⟩ := integrand_bounds hkp hpn hx (singleton_nonempty a)
  let c := (tiltScore n k x : ℂ)
  refine ⟨R, _, hR, fun z => (h.measurable z).const_mul _, ?_,
    h.integrable.const_mul (Real.exp (R * ‖c‖)), ?_⟩
  · have ht : Differentiable ℂ (tilt n k x) := by unfold tilt; fun_prop
    exact h.entire.mono fun _ hw => ht.mul hw
  · refine h.bound.mono fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ R := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz).le
    rw [norm_mul, tilt_eq_exp_score]
    have hn : ‖z * c‖ ≤ R * ‖c‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
    exact mul_le_mul ((Complex.norm_exp_le_exp_norm (z * c)).trans
      (Real.exp_le_exp.mpr hn)) (hw z hz) (norm_nonneg _) (Real.exp_pos _).le

private theorem combine_scores (u v a b d L z : ℂ) :
    Complex.exp (z * a) *
      (u * Complex.exp (z * b) * (v * Complex.exp (z * d)) *
       (Complex.exp (-2 * z * L) - 1)) =
    u * v * (Complex.exp (z * (a + b + d - 2 * L)) - Complex.exp (z * (a + b + d))) := by
  rw [show z * (a + b + d - 2 * L) = z * (a + b + d) + -2 * z * L by ring,
    Complex.exp_add, mul_add z (a + b) d, Complex.exp_add, mul_add z a b,
    Complex.exp_add]
  ring

private theorem tilted_eq (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (a : Gap n) (w : Domain n) (ht : ∀ i, 0 < w.1 i) (hy : 0 < w.2 a) :
    let c := (∏ i, Real.exp (-w.1 i)) * (w.2 a)⁻¹
    let A := tiltScore n k x + gammaScore (sectorShift n k) w.1 +
      gapRate n k p a * Real.log (w.2 a)
    let L := singleSumLog k p x a w
    (fun z => tilt n k x z * integrand k p x {a} z w) =
      (fun z : ℂ => (c : ℂ) * (Complex.exp (z * ((A : ℂ) - 2 * (L : ℂ))) -
        Complex.exp (z * (A : ℂ)))) := by
  have he : ∀ i, faceRatio k p x w i ∅ = 1 := fun i =>
    (faceRatio_eq hkp hpn hx ht i ∅).trans (GapPolynomial.eval_empty _ _)
  funext z
  simp only [integrand, activeKernel, singleton_delta, he, Real.log_one, sum_const_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, activeWeight, prod_singleton,
    tilt_eq_exp_score, shiftedGamma_eq_exp_score, gap_eq_exp_score _ hy,
    Complex.ofReal_add, Complex.ofReal_mul]
  exact combine_scores _ _ _ _ _ _ _

theorem single_integrand_cubic (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (a : Gap n) (w : Domain n) (ht : ∀ i, 0 < w.1 i) (hy : 0 < w.2 a) :
    deriv (deriv (fun z => tilt n k x z * integrand k p x {a} z w)) 0 =
      -4 * (singletonCubic k p x a w : ℂ) := by
  rw [tilted_eq hkp hpn hx a w ht hy, cubic_scalar, singletonCubic, ← mul_assoc]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
  ring


theorem singletonCubic_integrable (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (a : Gap n) :
    Integrable (singletonCubic k p x a) (ladderMeasure (Option (Fin n)) (Gap n)) := by
  obtain ⟨R, B, hR, h⟩ := tilted_bounds hkp hpn hx a
  refine (((h.second hR).1.const_mul ((-4 : ℂ)⁻¹)).re).congr ?_
  refine (ae_ladderMeasure _ _).mono fun w hw => ?_
  dsimp only
  rw [single_integrand_cubic hkp hpn hx a w hw.1 (hw.2 a).1,
    inv_mul_cancel_left₀ (by norm_num : (-4 : ℂ) ≠ 0)]
  rfl

/-- The coefficient of the third power after multiplication by the
single gap's linear factor. -/
theorem weighted_singleton_cubic (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (a : Gap n) :
    deriv (deriv (weightedFace n k p x {a})) 0 / 2 =
      ((-2 * gapRate n k p a * ∫ w, singletonCubic k p x a w
        ∂ladderMeasure (Option (Fin n)) (Gap n) : ℝ) : ℂ) := by
  obtain ⟨R, B, hR, h⟩ := tilted_bounds hkp hpn hx a
  have he : weightedFace n k p x {a} = fun z =>
      (gapRate n k p a : ℂ) * ∫ w, tilt n k x z * integrand k p x {a} z w
        ∂ladderMeasure (Option (Fin n)) (Gap n) := by
    funext z
    rw [weightedFace, prod_singleton, integral_const_mul, mul_left_comm]
    rfl
  have hi : (fun w => deriv (deriv (fun z =>
      tilt n k x z * integrand k p x {a} z w)) 0) =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)]
      (fun w => -4 * (singletonCubic k p x a w : ℂ)) :=
    (ae_ladderMeasure _ _).mono fun w hw =>
      single_integrand_cubic hkp hpn hx a w hw.1 (hw.2 a).1
  rw [he, deriv_const_mul_field', deriv_const_mul_field, (h.second hR).2.deriv,
    integral_congr_ae hi, integral_const_mul, integral_complex_ofReal]
  push_cast
  ring

end LadderBox.OrderedGaps
end
