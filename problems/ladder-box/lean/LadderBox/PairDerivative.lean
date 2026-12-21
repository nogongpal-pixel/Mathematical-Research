import LadderBox.FaceDerivative

/-!
# Two active gaps at cubic order

The pair is a mixed difference of the sum of logarithms. The two subtractions
stay inside the integral throughout the proof of absolute convergence.
-/

noncomputable section
namespace LadderBox.OrderedGaps

open MeasureTheory Finset
variable {n k p : ℕ} {x : ℝ} {a b : Gap n}

/-- Sum over sites after turning on exactly the spacings in `S`. -/
def sumLog (k p : ℕ) (x : ℝ) (w : Domain n) (S : Finset (Gap n)) : ℝ :=
  ∑ i, Real.log (faceRatio k p x w i S)

/-- Mixed difference with the exponential density and the logarithmic
spacing measures included. -/
def pairLog (k p : ℕ) (x : ℝ) (a b : Gap n) (w : Domain n) : ℝ :=
  (∏ i, Real.exp (-w.1 i)) * (w.2 a * w.2 b)⁻¹ *
    (sumLog k p x w {a,b} - sumLog k p x w {a} - sumLog k p x w {b})

/-- Contribution of one unordered pair before the common factor `-2`. -/
def pairContribution (n k p : ℕ) (x : ℝ) (a b : Gap n) : ℝ :=
  gapRate n k p a * gapRate n k p b *
    ∫ w, pairLog k p x a b w ∂ladderMeasure (Option (Fin n)) (Gap n)

theorem pairLog_swap (k p : ℕ) (x : ℝ) (a b : Gap n) :
    pairLog k p x a b = pairLog k p x b a := by
  funext w
  rw [pairLog, pairLog, pair_comm a b, mul_comm (w.2 a), sub_right_comm]

theorem pairContribution_swap (n k p : ℕ) (x : ℝ) (a b : Gap n) :
    pairContribution n k p x a b = pairContribution n k p x b a := by
  rw [pairContribution, pairContribution, pairLog_swap k p x a b, mul_comm (gapRate n k p a)]

theorem pair_delta (hab : a ≠ b) (f : Finset (Gap n) → ℂ) :
    gapDelta f {a,b} = f {a,b} - f {a} - f {b} + f ∅ := by
  rw [gapDelta_insert f (show a ∉ ({b} : Finset (Gap n)) by simp [hab]), singleton_delta]
  simp only [insert_empty_eq]
  ring

theorem pair_integrand (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hab : a ≠ b)
    (w : Domain n) (ht : ∀ i, 0 < w.1 i) (ha : 0 < w.2 a) (hb : 0 < w.2 b) :
    deriv (fun z => integrand k p x {a,b} z w) 0 = -2 * (pairLog k p x a b w : ℂ) := by
  have he : ∀ i, faceRatio k p x w i ∅ = 1 := fun i =>
    (faceRatio_eq hkp hpn hx ht i ∅).trans (GapPolynomial.eval_empty _ _)
  let A (S : Finset (Gap n)) : ℂ := ↑(sumLog k p x w S)
  have hd (S : Finset (Gap n)) :=
    (((hasDerivAt_id' (0:ℂ)).const_mul (-2)).mul_const (A S)).cexp
  have hm := ((differentiable_activeWeight {a,b} (sectorShift n k)
    (gapRate n k p) w 0).hasDerivAt.mul
    ((((hd {a,b}).sub (hd {a})).sub (hd {b})).add_const 1)).deriv
  simp only [integrand, activeKernel, pair_delta hab, he, Real.log_one,
    sum_const_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  refine hm.trans ?_
  simp [activeWeight, shiftedGamma, pairLog, A, sumLog, Complex.exp_neg,
    ← Complex.ofReal_exp, Real.exp_log ha, Real.exp_log hb, Real.exp_neg, hab]
  ring

/-- Integrability of the mixed difference follows from the Cauchy estimate
for the derivative of the full active kernel. -/
theorem pairLog_integrable (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hab : a ≠ b) :
    Integrable (pairLog k p x a b) (ladderMeasure (Option (Fin n)) (Gap n)) := by
  obtain ⟨R, B, hR, h⟩ := integrand_bounds hkp hpn hx (insert_nonempty a {b})
  have hi := ((h.first (Metric.mem_ball_self hR)).1.const_mul ((-2 : ℂ)⁻¹)).re
  refine hi.congr ((ae_ladderMeasure _ _).mono fun w hw => ?_)
  change Complex.re ((-2 : ℂ)⁻¹ * deriv (fun v => integrand k p x {a,b} v w) 0) = _
  rw [pair_integrand hkp hpn hx hab w hw.1 (hw.2 a).1 (hw.2 b).1,
    inv_mul_cancel_left₀ (by norm_num : (-2 : ℂ) ≠ 0)]
  exact Complex.ofReal_re _

theorem weighted_pair (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hab : a ≠ b) :
    deriv (weightedFace n k p x {a,b}) 0 = -2 * (pairContribution n k p x a b : ℂ) := by
  rw [weighted_derivative hkp hpn hx (insert_nonempty a {b}),
    prod_insert (by simp [hab]), prod_singleton, pairContribution,
    Complex.ofReal_mul, Complex.ofReal_mul, ← integral_complex_ofReal,
    mul_left_comm (-2 : ℂ), ← integral_const_mul (-2 : ℂ)]
  exact congrArg (fun z => (gapRate n k p a : ℂ) * gapRate n k p b * z)
    (integral_congr_ae ((ae_ladderMeasure _ _).mono fun w hw =>
      pair_integrand hkp hpn hx hab w hw.1 (hw.2 a).1 (hw.2 b).1))

/-- The complete Taylor term supported on the pair. -/
theorem faceJet_pair (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hab : a ≠ b) (q : ℂ) :
    faceJet n k p x {a,b} q = -2 * q^3 * (pairContribution n k p x a b : ℂ) := by
  simp only [faceJet, card_pair hab, show (2 : ℕ) ≠ 1 by decide, if_false, if_true,
    weighted_pair hkp hpn hx hab]
  ring

end LadderBox.OrderedGaps
end
