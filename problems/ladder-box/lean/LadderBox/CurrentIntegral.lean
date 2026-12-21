import LadderBox.CurrentJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Transport of the Schwinger integral to ordered current coordinates. The
nonnegative version also holds before a convergence strip has been proved.
-/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory Matrix Finset
open scoped Matrix ENNReal
variable {n : ℕ}

local instance : Measure.IsAddHaarMeasure (volume : Measure (P n)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n)) :=
    isAddHaarMeasure_volume_pi (Fin (n+1))
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure ℝ)
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n × V n × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure (V n × ℝ))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure (V n × V n × ℝ))

theorem current_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : P n → F) :
    ∫ p in positive n, g p =
      ∫ u in region n, (chainMatrix (decode u)).det ^ 2 • g (decode u) := by
  have hd : ∀ u ∈ region n,
      HasFDerivWithinAt decode (fderiv ℝ decode u) (region n) u :=
    fun u hu => (decode_strict hu).hasFDerivAt.hasFDerivWithinAt
  rw [← (decode_bijOn n).image_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume (region_open n).measurableSet hd
      (decode_bijOn n).injOn]
  apply setIntegral_congr_fun (region_open n).measurableSet
  intro u hu
  change |jac decode u| • g (decode u) = _
  rw [decode_jac hu]

theorem current_lintegral (g : P n → ℝ≥0∞) :
    ∫⁻ p in positive n, g p =
      ∫⁻ u in region n, ENNReal.ofReal ((chainMatrix (decode u)).det ^ 2) * g (decode u) := by
  have hd : ∀ u ∈ region n,
      HasFDerivWithinAt decode (fderiv ℝ decode u) (region n) u :=
    fun u hu => (decode_strict hu).hasFDerivAt.hasFDerivWithinAt
  rw [← (decode_bijOn n).image_eq,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (region_open n).measurableSet hd
      (decode_bijOn n).injOn]
  apply setLIntegral_congr_fun (region_open n).measurableSet
  intro u hu
  change ENNReal.ofReal |jac decode u| * g (decode u) = _
  rw [decode_jac hu]

/-- Unnormalized density on the original positive Schwinger domain. -/
def schwinger (x q : ℝ) (p : P n) : ℝ :=
  Real.exp (-(p.1 ⬝ᵥ (chainMatrix p)⁻¹ *ᵥ p.2.1) -
    x * (p.2.2.1 0 * p.2.2.2 * (chainMatrix p)⁻¹ 0 (Fin.last n))) /
    (chainMatrix p).det ^ ((2 : ℝ) + q)

/-- Unnormalized density in the ordered coordinates (A,B,h,τ), before
the further replacement of each h by w/(AB). -/
def orderedDensity (x q : ℝ) (p : P n) : ℝ :=
  Real.exp (-x * p.2.2.2 - ∑ i, p.2.2.1 i * p.1 i * p.2.1 i) /
    (∏ i, (potential p.1 p.2.1 p.2.2.1 p.2.2.2 i) ^ 2 / p.2.2.1 i) ^ q

theorem schwinger_encode (x q : ℝ) {p : P n} (hp : p ∈ positive n) :
    (chainMatrix p).det ^ 2 * schwinger x q p = orderedDensity x q (encode p) := by
  let r := voltage p.1 p.2.1 p.2.2.1 p.2.2.2
  let h := resistance p.2.2.1 r
  have hr : ∀ i, 0 < r i := voltage_pos hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hh : ∀ i, 0 < h i := resistance_pos hp.2.2.1 hr
  have hr' : ∀ i, r i ≠ 0 := fun i => (hr i).ne'
  have hh' : ∀ i, h i ≠ 0 := fun i => (hh i).ne'
  have hs : chainMatrix p *ᵥ r = Pi.single 0 (p.2.2.1 0) := voltage_spec hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hf : diagonal r * chainMatrix p * diagonal r = chainLaplacian h :=
    factor_voltage (a := p.1) (b := p.2.1) (c := p.2.2.1) (d := p.2.2.2) hs
  have ht := chain_terminal (c₀ := p.2.2.1 0) p.2.2.2 hr' hh' hf (by simp [h, resistance])
  have hb := chain_bilinear hr' hh' hf p.1 p.2.1
  have hd := chain_det hr' hf
  have hpos : 0 < (chainMatrix p).det := by
    rw [hd]
    exact prod_pos (fun i _ => div_pos (pow_pos (inv_pos.mpr (hr i)) _) (hh i))
  have hR (i) :
      potential (chainTail r p.1) (chainTail r p.2.1) h (r (Fin.last n) * p.2.2.2) i = (r i)⁻¹ :=
    (chain_reciprocal hr' hh' hf hs (Q_rows p.1 p.2.1 p.2.2.1 p.2.2.2) i).symm
  change _ = orderedDensity x q (chainTail r p.1, chainTail r p.2.1, h, r (Fin.last n) * p.2.2.2)
  simp only [schwinger, orderedDensity, hb, ht, hR, ← hd]
  rw [Real.rpow_add hpos, Real.rpow_two]
  rw [show ∀ s t : ℝ, -s - x * t = -x * t - s by intros; ring]
  have hn := hpos.ne'
  have hpq := (Real.rpow_pos_of_pos hpos q).ne'
  field_simp

theorem schwinger_decode (x q : ℝ) {u : P n} (hu : u ∈ region n) :
    (chainMatrix (decode u)).det ^ 2 * schwinger x q (decode u) = orderedDensity x q u := by
  rw [schwinger_encode x q (decode_maps hu), encode_decode hu]

theorem schwinger_integral (n : ℕ) (x q : ℝ) :
    ∫ p in positive n, schwinger x q p = ∫ u in region n, orderedDensity x q u := by
  rw [current_integral]
  exact setIntegral_congr_fun (region_open n).measurableSet (fun _ hu => schwinger_decode x q hu)

theorem schwinger_lintegral (n : ℕ) (x q : ℝ) :
    ∫⁻ p in positive n, ENNReal.ofReal (schwinger x q p) =
      ∫⁻ u in region n, ENNReal.ofReal (orderedDensity x q u) := by
  rw [current_lintegral]
  apply setLIntegral_congr_fun (region_open n).measurableSet
  intro u hu
  dsimp only
  rw [← schwinger_decode x q hu, ENNReal.ofReal_mul (sq_nonneg _)]

/-- Convergence is preserved in either direction. -/
theorem schwinger_integrable_iff (n : ℕ) (x q : ℝ) :
    IntegrableOn (schwinger x q) (positive n) ↔ IntegrableOn (orderedDensity x q) (region n) := by
  have hd : ∀ u ∈ region n,
      HasFDerivWithinAt decode (fderiv ℝ decode u) (region n) u :=
    fun u hu => (decode_strict hu).hasFDerivAt.hasFDerivWithinAt
  rw [← (decode_bijOn n).image_eq,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (region_open n).measurableSet hd (decode_bijOn n).injOn]
  refine integrableOn_congr_fun ?_ (region_open n).measurableSet
  intro u hu
  change |jac decode u| * schwinger x q (decode u) = _
  rw [decode_jac hu, schwinger_decode x q hu]

end LadderBox.Ordered
