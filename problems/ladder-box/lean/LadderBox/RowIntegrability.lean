import LadderBox.PairClassification
import LadderBox.RowValue

/-! # Absolute integrability of each separate two-gap row

Using the Cauchy estimate at a single site avoids taking absolute
values of the potentially divergent logarithms separately. -/
noncomputable section
namespace LadderBox.OrderedGaps

open MeasureTheory Finset
variable {n k p : ℕ} {x : ℝ} {a b : Gap n}

private def siteKernel (k p : ℕ) (x : ℝ) (i : Fin n) (S : Finset (Gap n)) (q : ℂ) (w : Domain n) :=
  activeKernel S (activeWeight S (sectorShift n k) (gapRate n k p))
    (fun u (_ : Fin 1) => faceRatio k p x u i) q w

private theorem site_bounds (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (i : Fin n) {S : Finset (Gap n)} (hS : S.Nonempty) :
    ∃ R B, 0 < R ∧ DiskBounds (ladderMeasure (Option (Fin n)) (Gap n))
      (siteKernel k p x i S) 0 R B := by
  let β := sectorShift n k
  let rate := gapRate n k p
  obtain ⟨R, η, hR, hη, he, B, hb, hu⟩ :=
    activeWeight_exists hS β rate 1 (budgetConstant hkp hpn hx)
  refine ⟨R, _, hR, activeKernel_bounds (P := fun u (_ : Fin 1) => faceRatio k p x u i)
    hS (measurable_activeWeight S β rate)
    (differentiable_activeWeight S β rate) (fun _ => faceRatio_measurable k p x i)
    hR hη he hb (hu.mono fun w h => ?_)⟩
  let r := Sector.ofGamma hkp hpn hx h.1
  have hy : ∀ j, 0 ≤ w.2 j ∧ w.2 j ≤ 1 := fun j => ⟨(h.2.1 j).1.le, (h.2.1 j).2.le⟩
  have hface : ∀ i J, faceRatio k p x w i J = (r.poly i).eval w.2 J :=
    faceRatio_eq hkp hpn hx h.1
  exact ⟨w.2, r.budget, r.budget_pos.le, fun j _ => (hy j).1,
    fun _ J _ => by simpa only [hface] using (r.poly i).eval_bounds hy (r.coeff_le_budget i) J,
    fun _ j _ J _ => by simpa only [hface] using (r.poly i).eval_insert hy (r.coeff_le_budget i) J j,
    h.2.2 _ r.budget_pos.le (gamma_budget_le hkp hpn hx h.1)⟩

private theorem site_deriv (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (i : Fin n) (hab : a ≠ b)
    (w : Domain n) (ht : ∀ i, 0 < w.1 i) (ha : 0 < w.2 a) (hb : 0 < w.2 b) :
    deriv (fun z => siteKernel k p x i {a,b} z w) 0 =
      -2 * (((∏ j, Real.exp (-w.1 j)) * (w.2 a * w.2 b)⁻¹ *
        (Real.log (faceRatio k p x w i {a,b}) - Real.log (faceRatio k p x w i {a}) -
          Real.log (faceRatio k p x w i {b})) : ℝ) : ℂ) := by
  have he : faceRatio k p x w i ∅ = 1 :=
    (faceRatio_eq hkp hpn hx ht i ∅).trans (GapPolynomial.eval_empty _ _)
  let A (S : Finset (Gap n)) : ℂ := ↑(Real.log (faceRatio k p x w i S))
  have hd (S : Finset (Gap n)) :=
    (((hasDerivAt_id' (0:ℂ)).const_mul (-2)).mul_const (A S)).cexp
  have hm := ((differentiable_activeWeight {a,b} (sectorShift n k)
    (gapRate n k p) w 0).hasDerivAt.mul
    ((((hd {a,b}).sub (hd {a})).sub (hd {b})).add_const 1)).deriv
  simp only [siteKernel, activeKernel, pair_delta hab, Fin.sum_univ_one, he, Real.log_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  refine hm.trans ?_
  simp [activeWeight, shiftedGamma, A, Complex.exp_neg,
    ← Complex.ofReal_exp, Real.exp_log ha, Real.exp_log hb, Real.exp_neg, hab]
  ring

/-- Integrability of the mixed difference follows from the Cauchy estimate
for the derivative of the active kernel of this one site. -/
theorem rowKernel_integrable (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    {i : Fin n} {r : PairRow} (hs : rowSite r k p i) :
    Integrable (rowKernel r x i) (ladderMeasure (Option (Fin n)) (Gap n)) := by
  let a := rowLeft r i
  let b := rowRight r i
  have hab : a ≠ b := row_distinct hkp hpn hs
  obtain ⟨R, B, hR, h⟩ := site_bounds hkp hpn hx i (insert_nonempty a {b})
  have hi := ((h.first (Metric.mem_ball_self hR)).1.const_mul ((-2 : ℂ)⁻¹)).re
  refine hi.congr ((ae_ladderMeasure _ _).mono fun w hw => ?_)
  change Complex.re ((-2 : ℂ)⁻¹ * deriv (fun v => siteKernel k p x i {a,b} v w) 0) = _
  rw [site_deriv hkp hpn hx i hab w hw.1 (hw.2 a).1 (hw.2 b).1,
    inv_mul_cancel_left₀ (by norm_num : (-2 : ℂ) ≠ 0), Complex.ofReal_re]
  exact congrArg (fun z => (∏ j, Real.exp (-w.1 j)) * (w.2 a * w.2 b)⁻¹ * z)
    (row_log_eq hkp hpn hx hw.1 w.2 hs)

end LadderBox.OrderedGaps
end
