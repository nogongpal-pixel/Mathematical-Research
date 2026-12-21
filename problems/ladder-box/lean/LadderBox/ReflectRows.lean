import LadderBox.GammaRatio
import LadderBox.CubePair
import LadderBox.RowValue
import LadderBox.LogCubic
import LadderBox.JBounds

/-! # The two rows related by dilogarithmic reflection -/
noncomputable section
namespace LadderBox.Obs
open MeasureTheory Real Set

def valNine := ∫ b, (Scalar.I (1/(1+b)) - Scalar.I 1)/b ∂unit
def valEleven := ∫ b, Scalar.I (b/(1+b))/b ∂unit

namespace Reflection

def scale (r : Bool) (b : ℝ) := (if r then 1 else b) / (1+b)

def inc (r : Bool) (a b z : ℝ) :=
  log (1 + scale r b * a * z) - if r then log (1 + a*z) else 0

def mean (r : Bool) (p : ℝ × ℝ) :=
  (Scalar.f (scale r p.2 * p.1) - if r then Scalar.f p.1 else 0) / (p.1*p.2)

def outer (r : Bool) (b : ℝ) :=
  (Scalar.I (scale r b) - if r then Scalar.I 1 else 0) / b

theorem scale_pos (r : Bool) {b : ℝ} (hb : 0 < b) : 0 < scale r b := by
  cases r <;> simp only [scale, Bool.false_eq_true, if_false, if_true] <;> positivity

private theorem inc_bound (r : Bool) {a b z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    ‖inc r a b z‖ ≤ log (1 + a*b*z) := by
  have h := mul_pos ha hz
  have hp := add_pos zero_lt_one hb
  cases r
  · simp only [inc, scale, Bool.false_eq_true, if_false, sub_zero]
    rw [Real.norm_of_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))]
    apply log_le_log (by positivity)
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right
        (div_le_self hb.le (le_add_of_nonneg_right hb.le)) ha.le).trans_eq
        (mul_comm _ _)) hz.le) 1
  · simp only [inc, scale, if_true]
    have hs : 0 < 1 + 1/(1+b)*a*z := by positivity
    have hl : 1 + 1/(1+b)*a*z ≤ 1 + a*z := by
      gcongr
      exact mul_le_of_le_one_left ha.le (div_le_self zero_le_one (le_add_of_nonneg_right hb.le))
    rw [Real.norm_of_nonpos (sub_nonpos.mpr (log_le_log hs hl)), neg_sub,
      ← log_div (by positivity) hs.ne']
    apply log_le_log (by positivity)
    rw [div_le_iff₀ hs]
    field_simp
    nlinarith [mul_pos (mul_pos ha hb) hz,
      mul_pos (mul_pos (mul_pos (mul_pos ha hb) hz) ha) hz, mul_pos (mul_pos (mul_pos ha hb) hz) hb]

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {c d : κ} {j k : ι}

def core (r : Bool) (c d : κ) (p : ℝ × ℝ) (w : κ → ℝ) :=
  (∏ i, exp (-w i)) * inc r p.1 p.2 (w c / w d) / (p.1*p.2)

theorem inner (r : Bool) (hcd : c ≠ d) (p : ℝ × ℝ) (ha : 0 < p.1) (hb : 0 < p.2) :
    Integrable (core r c d p) (positiveOrthant κ) ∧
    (∫ w, core r c d p w ∂positiveOrthant κ) = mean r p ∧
    (∫ w, ‖core r c d p w‖ ∂positiveOrthant κ) ≤ Scalar.f (p.1*p.2)/(p.1*p.2) := by
  have ht := mul_pos (scale_pos r hb) ha
  have h₀ : Integrable (fun w : κ → ℝ =>
      (∏ i, exp (-w i)) * (if r then log (1 + p.1*(w c / w d)) else 0)) (positiveOrthant κ) := by
    split_ifs
    · exact Ratio.gamma_log_integrable hcd ha
    · simp
  have h₁ := Ratio.gamma_log_integrable hcd ht
  have hi : Integrable (core r c d p) (positiveOrthant κ) := by
    unfold core inc
    simp only [mul_sub]
    exact (h₁.sub h₀).div_const _
  refine ⟨hi, ?_, ?_⟩
  · simp only [core, inc, mul_sub, integral_div, integral_sub h₁ h₀, Ratio.gamma_log_expectation hcd ht, mean]
    split_ifs
    · rw [Ratio.gamma_log_expectation hcd ha]
    · simp
  · rw [← Ratio.gamma_log_expectation hcd (mul_pos ha hb), ← integral_div]
    refine integral_mono_ae hi.norm ((Ratio.gamma_log_integrable hcd (mul_pos ha hb)).div_const _) ?_
    filter_upwards [ae_positiveOrthant κ] with w hw
    dsimp only [core]
    rw [norm_div, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ∏ i, exp (-w i)),
      Real.norm_of_nonneg (mul_pos ha hb).le]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (inc_bound r ha hb (div_pos (hw c) (hw d))) (by positivity)) (mul_pos ha hb).le


private theorem sq_pos : ∀ᵐ p ∂unit.prod unit, 0 < p.1 ∧ 0 < p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
    (ae_restrict_mem measurableSet_Ioo), Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
    (ae_restrict_mem measurableSet_Ioo)] with p hx hy
  exact ⟨hx.1, hy.1⟩

def joint (r : Bool) (c d : κ) (p : (κ → ℝ) × ℝ × ℝ) :=
  core r c d p.2 p.1

theorem joint_int (r : Bool) (hcd : c ≠ d) :
    Integrable (joint r c d) ((positiveOrthant κ).prod (unit.prod unit)) := by
  have hm : Measurable (joint r c d) := by
    unfold joint core inc scale
    cases r <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨sq_pos.mono fun p hp => (inner r hcd p hp.1 hp.2).1, ?_⟩
  refine (jointF zero_lt_one).mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards [sq_pos] with p hp
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [one_mul] using (inner r hcd p hp.1 hp.2).2.2

private theorem mean_eq (r : Bool) (hcd : c ≠ d) :
    (fun p => ∫ w, joint r c d (w,p) ∂positiveOrthant κ) =ᵐ[unit.prod unit] mean r :=
  sq_pos.mono fun p hp => (inner r hcd p hp.1 hp.2).2.1

theorem mean_int (r : Bool) : Integrable (mean r) (unit.prod unit) :=
  have h : (false : Bool) ≠ true := by decide
  (joint_int r h).integral_prod_right.congr (mean_eq r h)

theorem outer_eq (r : Bool) :
    (fun b => ∫ a, mean r (a,b) ∂unit) =ᵐ[unit] outer r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
  have h := scale_pos r hb.1
  have he := rescale h (Scalar.integrable_I h)
  have h₀ := rescale zero_lt_one (Scalar.integrable_I zero_lt_one)
  simp only [one_mul] at h₀
  simp only [mean, outer, sub_div, div_mul_eq_div_div]
  split_ifs
  · rw [integral_sub (he.1.div_const b) (h₀.1.div_const b), integral_div,
      integral_div, he.2, h₀.2]
    rfl
  · simp only [zero_div, sub_zero, integral_div, he.2]
    rfl

theorem outer_int (r : Bool) : Integrable (outer r) unit :=
  (mean_int r).integral_prod_right.congr (outer_eq r)

def value (r : Bool) := if r then valNine else valEleven

theorem outer_value (r : Bool) : (∫ b, outer r b ∂unit) = value r := by
  cases r <;> simp only [value, outer, valNine, valEleven, scale, Bool.false_eq_true,
    if_true, if_false, sub_zero]

theorem joint_value (r : Bool) (hcd : c ≠ d) :
    (∫ p, joint r c d p ∂(positiveOrthant κ).prod (unit.prod unit)) = value r := by
  rw [integral_prod_symm _ (joint_int r hcd), integral_congr_ae (mean_eq r hcd),
    integral_prod_symm _ (mean_int r), integral_congr_ae (outer_eq r), outer_value]


def projected (r : Bool) (c d : κ) (j k : ι) (w : (κ → ℝ) × (ι → ℝ)) :=
  core r c d (w.2 j,w.2 k) w.1

theorem projection (r : Bool) (hcd : c ≠ d) (hjk : j ≠ k) :
    Integrable (projected r c d j k) (ladderMeasure κ ι) ∧
    (∫ w, projected r c d j k w ∂ladderMeasure κ ι) = value r := by
  let f : (κ → ℝ) × (ι → ℝ) → (κ → ℝ) × ℝ × ℝ :=
    fun w => (w.1,w.2 j,w.2 k)
  have hp : MeasurePreserving f (ladderMeasure κ ι)
      ((positiveOrthant κ).prod (unit.prod unit)) :=
    (MeasurePreserving.id _).prod (Double.cubePair_preserving hjk)
  refine ⟨hp.integrable_comp_of_integrable (joint_int r hcd), ?_⟩
  refine Eq.trans ?_ (joint_value r hcd)
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable]
  · rfl
  · rw [hp.map_eq]
    exact (joint_int r hcd).aestronglyMeasurable

end Reflection

theorem valNine_add_valEleven : valNine + valEleven = Sector.zetaNat 3 := by
  change Reflection.value true + Reflection.value false = _
  rw [← Reflection.outer_value true, ← Reflection.outer_value false,
    ← integral_add (Reflection.outer_int true) (Reflection.outer_int false)]
  refine Eq.trans ?_ Scalar.paired_reflection
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Reflection.outer, Reflection.scale, Bool.false_eq_true, if_false, if_true]
  ring

end LadderBox.Obs


namespace LadderBox.OrderedGaps
open MeasureTheory Real Set
variable {n k p : ℕ} {i : Fin n} {x : ℝ}

private theorem identity_nine {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    log (1 + a*z + b) - log (1 + a*z) - log (1 + b) =
      Obs.Reflection.inc true a b z := by
  have hn : 0 < 1 + b := by positivity
  simp only [Obs.Reflection.inc, Obs.Reflection.scale, if_true]
  rw [sub_right_comm, ← log_div (by positivity) hn.ne',
    show (1 + a*z + b)/(1+b) = 1 + 1/(1+b)*a*z by field_simp; ring]

private theorem identity_eleven {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    log (1 + b + z*(a*b)) - log (1+b) = Obs.Reflection.inc false a b z := by
  have hn : 0 < 1 + b := by positivity
  simp only [Obs.Reflection.inc, Obs.Reflection.scale, Bool.false_eq_true, if_false, sub_zero]
  rw [← log_div (by positivity) hn.ne',
    show (1 + b + z*(a*b))/(1+b) = 1 + b/(1+b)*a*z by field_simp]

private theorem row_nine_ae (x : ℝ) (i : Fin n) :
    rowKernel .f9 x i =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)]
      Obs.Reflection.projected true (some (previousSite i)) (some i)
        (rowLeft .f9 i) (rowRight .f9 i) := by
  filter_upwards [ae_ladderMeasure (Option (Fin n)) (Gap n)] with w hw
  simp only [rowKernel, rowLog, rowA, rowB, rowC, mul_one, zero_mul, add_zero,
    Obs.Reflection.projected, Obs.Reflection.core,
    identity_nine (hw.2 (rowLeft .f9 i)).1 (hw.2 (rowRight .f9 i)).1
      (div_pos (hw.1 (some (previousSite i))) (hw.1 (some i)))]
  simp only [div_eq_mul_inv]
  rw [mul_right_comm]

private theorem row_eleven_ae (x : ℝ) (i : Fin n) :
    rowKernel .f11 x i =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)]
      Obs.Reflection.projected false (some (previousSite i)) (some i)
        (rowLeft .f11 i) (rowRight .f11 i) := by
  filter_upwards [ae_ladderMeasure (Option (Fin n)) (Gap n)] with w hw
  simp only [rowKernel, rowLog, rowA, rowB, rowC, mul_one, mul_zero, add_zero,
    log_one, sub_zero, Obs.Reflection.projected, Obs.Reflection.core,
    identity_eleven (hw.2 (rowLeft .f11 i)).1 (hw.2 (rowRight .f11 i)).1
      (div_pos (hw.1 (some (previousSite i))) (hw.1 (some i)))]
  simp only [div_eq_mul_inv]
  rw [mul_right_comm]

theorem row_nine (hkp : k ≤ p) (hpn : p ≤ n) (x : ℝ) (h : rowSite .f9 k p i) :
    Integrable (rowKernel .f9 x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
      rowValue .f9 x i = Obs.valNine := by
  have hc : some (previousSite i) ≠ some i := by
    simp only [rowSite] at h
    simp only [ne_eq, Option.some.injEq, Fin.ext_iff, previousSite]
    omega
  obtain ⟨hi, he⟩ := Obs.Reflection.projection true hc (row_distinct hkp hpn h)
  exact ⟨hi.congr (row_nine_ae x i).symm, (integral_congr_ae (row_nine_ae x i)).trans he⟩

theorem row_eleven (hkp : k ≤ p) (hpn : p ≤ n) (x : ℝ) (h : rowSite .f11 k p i) :
    Integrable (rowKernel .f11 x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
      rowValue .f11 x i = Obs.valEleven := by
  have hc : some (previousSite i) ≠ some i := by
    simp only [rowSite] at h
    simp only [ne_eq, Option.some.injEq, Fin.ext_iff, previousSite]
    omega
  obtain ⟨hi, he⟩ := Obs.Reflection.projection false hc (row_distinct hkp hpn h)
  exact ⟨hi.congr (row_eleven_ae x i).symm, (integral_congr_ae (row_eleven_ae x i)).trans he⟩

end LadderBox.OrderedGaps
end
