import LadderBox.Differentiate
import LadderBox.FaceTaylor

/-! # Differentiating the ordered integrals with one or two active gaps -/
noncomputable section
namespace LadderBox.OrderedGaps

open MeasureTheory Filter Finset
open scoped Topology
variable {n k p : ℕ} {x : ℝ}

def integrand (k p : ℕ) (x : ℝ) (S : Finset (Gap n)) (q : ℂ) (w : Domain n) :=
  activeKernel S (activeWeight S (sectorShift n k) (gapRate n k p)) (faceRatio k p x) q w

theorem integrand_bounds (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    ∃ R B, 0 < R ∧ DiskBounds (ladderMeasure (Option (Fin n)) (Gap n))
      (integrand k p x S) 0 R B := by
  let β := sectorShift n k
  let rate := gapRate n k p
  obtain ⟨R, η, hR, hη, he, B, hb, hu⟩ :=
    activeWeight_exists hS β rate n (budgetConstant hkp hpn hx)
  refine ⟨R, _, hR, activeKernel_bounds hS (measurable_activeWeight S β rate)
    (differentiable_activeWeight S β rate) (faceRatio_measurable k p x)
    hR hη he hb (hu.mono fun w h => ?_)⟩
  let r := Sector.ofGamma hkp hpn hx h.1
  have hy : ∀ j, 0 ≤ w.2 j ∧ w.2 j ≤ 1 := fun j => ⟨(h.2.1 j).1.le, (h.2.1 j).2.le⟩
  have hface : ∀ i J, faceRatio k p x w i J = (r.poly i).eval w.2 J :=
    faceRatio_eq hkp hpn hx h.1
  exact ⟨w.2, r.budget, r.budget_pos.le, fun j _ => (hy j).1,
    fun i J _ => by simpa only [hface] using (r.poly i).eval_bounds hy (r.coeff_le_budget i) J,
    fun i j _ J _ => by simpa only [hface] using (r.poly i).eval_insert hy (r.coeff_le_budget i) J j,
    h.2.2 _ r.budget_pos.le (gamma_budget_le hkp hpn hx h.1)⟩

theorem singleton_delta (a : Gap n) (f : Finset (Gap n) → ℂ) :
    gapDelta f {a} = f {a} - f ∅ := by
  have h : ({a} : Finset (Gap n)).powerset = {{a},∅} := by
    rw [← insert_empty_eq, powerset_insert, powerset_empty]
    simp
  rw [gapDelta, h, sum_insert (by simp)]
  simp
  ring

theorem weighted_derivative (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    deriv (weightedFace n k p x S) 0 = (∏ j ∈ S, (gapRate n k p j : ℂ)) *
     ∫ w, deriv (fun z => integrand k p x S z w) 0 ∂ladderMeasure (Option (Fin n)) (Gap n) := by
  obtain ⟨R, B, hR, h⟩ := integrand_bounds hkp hpn hx hS
  have hd := (h.first (Metric.mem_ball_self hR)).2
  have hm := (analytic_tilt n k x).differentiableAt.hasDerivAt.mul
    (hd.const_mul (∏ j ∈ S, (gapRate n k p j : ℂ)))
  have hz : (∫ w, integrand k p x S 0 w ∂ladderMeasure (Option (Fin n)) (Gap n)) = 0 :=
    faceIntegral_zero k p x _ _ hS
  exact hm.deriv.trans (by simp [hz, tilt])

def singletonLog (k p : ℕ) (x : ℝ) (a : Gap n) (w : Domain n) : ℝ :=
  (∏ i, Real.exp (-w.1 i)) * ((w.2 a)⁻¹ * ∑ i, Real.log (faceRatio k p x w i {a}))

theorem single_integrand (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (a : Gap n) (w : Domain n) (ht : ∀ i, 0 < w.1 i) (hy : 0 < w.2 a) :
    deriv (fun z => integrand k p x {a} z w) 0 = -2 * (singletonLog k p x a w : ℂ) := by
  have he : ∀ i, faceRatio k p x w i ∅ = 1 := fun i =>
    (faceRatio_eq hkp hpn hx ht i ∅).trans (GapPolynomial.eval_empty _ _)
  let A : ℂ := ↑(∑ i, Real.log (faceRatio k p x w i {a}))
  have hd := (((hasDerivAt_id' (0:ℂ)).const_mul (-2)).mul_const A).cexp.sub_const 1
  have hm := ((differentiable_activeWeight {a} (sectorShift n k) (gapRate n k p) w 0).hasDerivAt.mul hd).deriv
  simp only [integrand, activeKernel, singleton_delta, he, Real.log_one, sum_const_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  refine hm.trans ?_
  simp [activeWeight, shiftedGamma, singletonLog, A, Complex.exp_neg,
    ← Complex.ofReal_exp, Real.exp_log hy, Real.exp_neg]
  ring

theorem weighted_singleton (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (a : Gap n) :
    deriv (weightedFace n k p x {a}) 0 =
      -2 * ((gapRate n k p a * ∫ w, singletonLog k p x a w
        ∂ladderMeasure (Option (Fin n)) (Gap n) : ℝ) : ℂ) := by
  rw [weighted_derivative hkp hpn hx (singleton_nonempty a), prod_singleton,
    Complex.ofReal_mul, ← integral_complex_ofReal, mul_left_comm (-2 : ℂ), ← integral_const_mul (-2 : ℂ)]
  exact congrArg (fun z => (gapRate n k p a : ℂ) * z) (integral_congr_ae
    ((ae_ladderMeasure _ _).mono fun w h => single_integrand hkp hpn hx a w h.1 (h.2 a).1))

end LadderBox.OrderedGaps
end
