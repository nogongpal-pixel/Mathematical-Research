import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination

/-!
# The averaged dilogarithm in Section 5

Use inversion around the geometric mean of the two positive parameters to
evaluate the rational logarithmic integral without parameter differentiation.
-/

namespace LadderBox.Double
noncomputable section
open MeasureTheory Real Set Filter Topology

/-- Integral representation of the dilogarithm difference. -/
def d (t : ℝ) := log t / (t-1)

def zetaTwo : ℝ := ∫ t in Ioo (0 : ℝ) 1, d t

def kernel (z t : ℝ) := d t * ((z+1)/(z+t))

private theorem mass {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => 1/(z+t) - 1/(1+t)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), 1/(z+t) - 1/(1+t)) = -log z := by
  let f (t : ℝ) := log (z+t) - log (1+t)
  have der : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (1/(z+t) - 1/(1+t)) t :=
    fun t ht => have ht' : 0 ≤ t := ht
      (((hasDerivAt_id' t).const_add z).log (by dsimp; positivity)).sub
        (((hasDerivAt_id' t).const_add 1).log (by dsimp; positivity))
  have lim : Tendsto f atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := z-1)).div_atTop
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    have h' : Tendsto (fun t : ℝ => 1+(z-1)/(1+t)) atTop (𝓝 1) := by
      simpa only [add_zero] using h.const_add 1
    refine Tendsto.congr' ?_ (show Tendsto (fun t : ℝ => log (1+(z-1)/(1+t))) atTop
      (𝓝 0) by simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp h')
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [f, ← log_div (by positivity : z+t ≠ 0) (by positivity : 1+t ≠ 0)]
    congr 1
    field_simp
    ring
  have int : IntegrableOn (fun t : ℝ => 1/(z+t) - 1/(1+t)) (Ioi 0) :=
    (le_total z 1).elim
      (fun h => integrableOn_Ioi_deriv_of_nonneg' der (fun t ht =>
        sub_nonneg.mpr (one_div_le_one_div_of_le (add_pos hz ht) (add_le_add_right h _))) lim)
      (fun h => integrableOn_Ioi_deriv_of_nonpos' der (fun t ht =>
        sub_nonpos.mpr (one_div_le_one_div_of_le (add_pos zero_lt_one ht)
          (add_le_add_right h _))) lim)
  exact ⟨int, by simpa [f] using integral_Ioi_of_hasDerivAt_of_tendsto' der int lim⟩

theorem inv_transform {z : ℝ} (hz : 0 < z) (g : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), g t) = ∫ t in Ioi (0 : ℝ), z/t^2 * g (z/t) := by
  have img : (fun t => z / t) '' Ioi 0 = Ioi 0 :=
    Set.Subset.antisymm (Set.image_subset_iff.mpr (fun t ht => div_pos hz ht))
      (fun t ht => ⟨z/t, div_pos hz ht, div_div_cancel₀ hz.ne'⟩)
  have inj : InjOn (fun t => z / t) (Ioi 0) :=
    fun a _ b _ h => by simpa [div_div_cancel₀ hz.ne'] using congrArg (fun t => z/t) h
  have der : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => z/t) (-(z/t^2)) (Ioi 0) t :=
    fun t ht => by simpa [neg_div] using ((hasDerivAt_const t z).div (hasDerivAt_id' t)
      (ne_of_gt ht)).hasDerivWithinAt (s := Ioi 0)
  refine (congrArg (fun s => ∫ t in s, g t) img.symm).trans
    ((integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj g).trans
      (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)))
  simp only [abs_neg, abs_of_nonneg (div_nonneg hz.le (sq_nonneg t)), smul_eq_mul]

theorem d_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ d t :=
  (le_total t 1).elim
    (fun h => div_nonneg_of_nonpos (log_nonpos ht.le h) (sub_nonpos.mpr h))
    (fun h => div_nonneg (log_nonneg h) (sub_nonneg.mpr h))

theorem d_int : IntegrableOn d (Ioo 0 1) := by
  have hint : IntegrableOn (fun t : ℝ => 1 - log t) (Ioo 0 1) :=
    (((intervalIntegrable_const (c := (1 : ℝ))).sub intervalIntegral.intervalIntegrable_log').1).mono_set
      Ioo_subset_Ioc_self
  refine hint.integrable.mono' (Real.measurable_log.div (measurable_id.sub measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_of_nonneg (d_nonneg ht.1), d, div_le_iff_of_neg (sub_neg.mpr ht.2)]
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (inv_pos.mpr ht.1)) ht.1.le
  rw [log_inv, sub_mul, inv_mul_cancel₀ ht.1.ne'] at h
  linarith

theorem kernel_lo {z : ℝ} (hz : 0 < z) : IntegrableOn (kernel z) (Ioo 0 1) :=
  d_int.mul_continuousOn_of_subset
    (show ContinuousOn (fun t => (z+1)/(z+t)) (Icc (0 : ℝ) 1) from
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun _ ht => (add_pos_of_pos_of_nonneg hz ht.1).ne')
    measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

private theorem kernel_hi {z : ℝ} (hz : 0 < z) :
    IntegrableOn (kernel z) (Ioi 1) ∧
    (∫ t in Ioi (1 : ℝ), kernel z t) = ∫ t in Ioo (0 : ℝ) 1, kernel z⁻¹ t := by
  have img : (fun t : ℝ => t⁻¹) '' Ioo 0 1 = Ioi 1 :=
    Subset.antisymm (Set.image_subset_iff.mpr (fun _ ht => one_lt_inv_iff₀.mpr ht))
      (fun t ht => ⟨t⁻¹, ⟨inv_pos.mpr (lt_trans zero_lt_one ht), inv_lt_one_of_one_lt₀ ht⟩,
        inv_inv t⟩)
  have der : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t => t⁻¹) (-(t^2)⁻¹) (Ioo 0 1) t :=
    fun t ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt
  have inj : InjOn (fun t : ℝ => t⁻¹) (Ioo 0 1) := inv_injective.injOn
  have hke : EqOn (fun t => |-(t^2)⁻¹| • kernel z t⁻¹) (kernel z⁻¹) (Ioo 0 1) := by
    intro t ht
    have ht' := ht.1
    have ha : t-1 ≠ 0 := (sub_neg.mpr ht.2).ne
    have hb : 1-t ≠ 0 := (sub_pos.mpr ht.2).ne'
    simp only [smul_eq_mul, kernel, d, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),
      log_inv]
    field_simp
    ring
  rw [← img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo der inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der inj]
  exact ⟨(kernel_lo (inv_pos.mpr hz)).congr_fun hke.symm measurableSet_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hke⟩

theorem kernel_int {z : ℝ} (hz : 0 < z) : IntegrableOn (kernel z) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (kernel_lo hz)).union (kernel_hi hz).1

theorem square_identity :
    ∫ t in Ioo (0 : ℝ) 1, 2 * d t - kernel 1 t = zetaTwo / 2 := by
  have img : (fun t : ℝ => t^2) '' Ioo 0 1 = Ioo 0 1 :=
    Subset.antisymm (Set.image_subset_iff.mpr (fun t ht =>
      ⟨sq_pos_of_pos ht.1, (sq_lt_one_iff_abs_lt_one t).mpr (by
        simpa only [abs_of_pos ht.1] using ht.2)⟩))
      (fun t ht => ⟨√t, ⟨Real.sqrt_pos.mpr ht.1, by
        have h := Real.sqrt_lt_sqrt ht.1.le ht.2
        simpa using h⟩, Real.sq_sqrt ht.1.le⟩)
  have inj : InjOn (fun t : ℝ => t^2) (Ioo 0 1) := fun a ha b hb h =>
    by nlinarith [ha.1, hb.1]
  have der : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t => t^2) (2*t) (Ioo 0 1) t :=
    fun t _ => by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Ioo 0 1)
  have int := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der inj d
  rw [img] at int
  rw [zetaTwo, int, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have ht' := ht.1
  have ha : t-1 ≠ 0 := (sub_neg.mpr ht.2).ne
  have hb : t^2-1 ≠ 0 := by nlinarith [ht.2]
  simp only [kernel, d, smul_eq_mul, abs_of_pos (by positivity : 0 < 2*t),
    Real.log_pow, Nat.cast_ofNat]
  field_simp
  ring

private theorem kernel_one : (∫ t in Ioi (0 : ℝ), kernel 1 t) = 3 * zetaTwo := by
  have lo := kernel_lo zero_lt_one
  have lo' : IntegrableOn (kernel 1) (Ioc 0 1) := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr lo
  have hs := square_identity
  rw [integral_sub (d_int.integrable.const_mul 2) lo, integral_const_mul] at hs
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi lo' (kernel_hi zero_lt_one).1,
      (kernel_hi zero_lt_one).2, inv_one, integral_Ioc_eq_integral_Ioo]
  unfold zetaTwo at *
  linear_combination -2 * hs

private theorem difference {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    kernel z t - kernel 1 t = -log t * (1/(z+t)-1/(1+t)) := by
  by_cases h : t = 1
  · simp [kernel, d, h]
  · have h' := sub_ne_zero.mpr h
    unfold kernel d
    field_simp
    ring

/-- Symmetry under the involution `t ↦ z / t` evaluates the difference
between the kernels at `z` and at `1`. -/
theorem integral_kernel {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), kernel z t) = 3*zetaTwo + (log z)^2/2 := by
  let g (t : ℝ) := kernel z t - kernel 1 t
  have ig : IntegrableOn g (Ioi 0) := (kernel_int hz).integrable.sub (kernel_int zero_lt_one)
  have shift : (∫ t in Ioi (0 : ℝ), g t) =
      -log z * (-log z) - ∫ t in Ioi (0 : ℝ), g t :=
    calc
      _ = ∫ t in Ioi (0 : ℝ), z/t^2 * g (z/t) := inv_transform hz g
      _ = ∫ t in Ioi (0 : ℝ), -log z * (1/(z+t)-1/(1+t)) - g t := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht' : 0 < t := ht
        simp only [g, difference hz ht', difference hz (div_pos hz ht'),
          log_div hz.ne' ht'.ne']
        field_simp
        ring
      _ = _ := by rw [integral_sub ((mass hz).1.integrable.const_mul _) ig,
        integral_const_mul, (mass hz).2]
  unfold g at shift
  rw [integral_sub (kernel_int hz) (kernel_int zero_lt_one), kernel_one] at shift
  linear_combination shift / 2

/-- The rational logarithmic integral in Section 5, in its original sign convention. -/
theorem rational_log {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), log t * (1/(1-t)+1/(z+t))) = -(3*zetaTwo + (log z)^2/2) := by
  rw [← integral_kernel hz, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 < t := ht
  by_cases h : t = 1
  · simp [kernel, d, h]
  · have h' := sub_ne_zero.mpr h
    have h'' := sub_ne_zero.mpr (Ne.symm h)
    unfold kernel d
    field_simp
    ring

def p (r : ℝ) := ((1+r)^2)⁻¹
def I (x : ℝ) := ∫ t in Ioo (0 : ℝ) x, d t
def T (x : ℝ) := ∫ t in Ioo (0 : ℝ) x, I t/t
def h (t : ℝ) := (3*zetaTwo + (log t)^2/2)/(1+t)
def H (x : ℝ) := ∫ t in Ioo (0 : ℝ) x, h t

private theorem p_der {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ => -(1+u)⁻¹) (p t) t := by
  simpa [p, neg_div] using (((hasDerivAt_id' t).const_add 1).inv
    (show 1+t ≠ 0 by positivity)).neg

theorem p_int : IntegrableOn p (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), p r) = 1 := by
  have hp : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ p r := fun r _ => inv_nonneg.mpr (sq_nonneg _)
  have der : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -(1+t)⁻¹) (p r) r :=
    fun _ hr => p_der hr
  have hl : Tendsto (fun t : ℝ => -(1+t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' der hp hl, by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' der hp hl⟩

private theorem cdf {x : ℝ} (hx : 0 < x) : (∫ r in Ioo (0 : ℝ) x, p r) = x/(1+x) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
    (p_int.1.mono_set (show Ioc 0 x ⊆ Ioi 0 from Ioc_subset_Ioi_self))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
      (show ContinuousOn (fun t : ℝ => -(1+t)⁻¹) (Icc 0 x) from fun _ ht =>
        (p_der ht.1).continuousAt.continuousWithinAt) (fun _ ht => p_der ht.1.le) hint]
  field_simp
  ring

private theorem swap_nonneg {s : Set ℝ} (hs : MeasurableSet s)
    (F : ℝ → ℝ → ℝ) (G D : ℝ → ℝ)
    (hf : Measurable (Function.uncurry F))
    (hn : ∀ t ∈ s, ∀ r ∈ Ioi (0 : ℝ), 0 ≤ F t r)
    (hi : ∀ t ∈ s, IntegrableOn (F t) (Ioi 0))
    (hg : ∀ t ∈ s, (∫ r in Ioi (0 : ℝ), F t r) = G t)
    (hint : IntegrableOn G s)
    (hd : ∀ r ∈ Ioi (0 : ℝ), (∫ t in s, F t r) = D r) :
    IntegrableOn D (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), D r) = ∫ t in s, G t := by
  have hall : Integrable (Function.uncurry F)
      ((volume.restrict s).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨(ae_restrict_mem hs).mono hi, hint.integrable.congr ?_⟩
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [← hg t ht]
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun r hr => (norm_of_nonneg (hn t ht r hr)).symm)
  exact ⟨hall.integral_prod_right.congr ((ae_restrict_mem measurableSet_Ioi).mono hd),
    (setIntegral_congr_fun measurableSet_Ioi (show EqOn (fun r => ∫ t in s, F t r) D
      (Ioi 0) from hd)).symm.trans
      ((integral_integral_swap hall).symm.trans (setIntegral_congr_fun hs hg))⟩

private theorem d_meas : Measurable d := Real.measurable_log.div (measurable_id.sub measurable_const)
private theorem p_meas : Measurable p := by unfold p; fun_prop

theorem average_I {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun r => p r * I (x/r)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), p r * I (x/r)) = x/(1+x) * (3*zetaTwo + (log x)^2/2) := by
  let F (t r : ℝ) := if r < x/t then d t * p r else 0
  have fs (t : ℝ) : F t = (Iio (x/t)).indicator (fun r => d t * p r) := by
    ext r
    simp [F, Set.indicator]
  rw [← integral_kernel hx, ← integral_const_mul]
  refine swap_nonneg measurableSet_Ioi F _ _ ?_ ?_ ?_ ?_
    ((kernel_int hx).integrable.const_mul _) ?_
  · exact Measurable.ite (measurableSet_lt measurable_snd (measurable_const.div measurable_fst))
      ((d_meas.comp measurable_fst).mul (p_meas.comp measurable_snd)) measurable_const
  · intro t ht r _
    unfold F
    split
    · exact mul_nonneg (d_nonneg ht) (inv_nonneg.mpr (sq_nonneg _))
    · exact le_rfl
  · intro t _
    rw [fs]
    exact (p_int.1.integrable.const_mul _).indicator measurableSet_Iio
  · intro t ht
    have ht' : 0 < t := ht
    rw [fs, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
      cdf (div_pos hx ht'), kernel]
    field_simp
    ring
  · intro r hr
    have hr' : 0 < r := hr
    have he : EqOn (fun t => F t r) ((Iio (x/r)).indicator (fun t => p r * d t)) (Ioi 0) :=
      fun t ht => by
        simp [F, Set.indicator, lt_div_iff₀ (show 0 < t from ht), lt_div_iff₀ hr',
          mul_comm r t, mul_comm (p r)]
    rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, integral_const_mul, I]

/-- Since inversion preserves the ratio distribution, the nested integral
`I(z/r)` computes the mean of `ζ₂ - Li₂(1-zr)`. -/
theorem average_dilog {z : ℝ} (hz : 0 < z) :
    (∫ r in Ioi (0 : ℝ), p r * (zetaTwo - I (z*r))) =
      zetaTwo - z/(1+z) * (3*zetaTwo + (log z)^2/2) := by
  rw [inv_transform zero_lt_one]
  calc
    _ = ∫ r in Ioi (0 : ℝ), p r * zetaTwo - p r * I (z/r) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have hr' : 0 < r := hr
      simp only [p, one_div, ← div_eq_mul_inv z]
      field_simp
      ring
    _ = _ := by rw [integral_sub (p_int.1.integrable.mul_const _) (average_I hz).1,
      integral_mul_const, p_int.2, one_mul, (average_I hz).2]

theorem log_rpow_cont {a x : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => log t * t^a) (Icc 0 x) := by
  intro t ht
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    simpa [ContinuousWithinAt] using tendsto_log_mul_rpow_nhdsGT_zero ha
  · exact ((continuousAt_log hp.ne').mul
      (Real.continuousAt_rpow_const t a (Or.inr ha.le))).continuousWithinAt

theorem log_int {x : ℝ} (hx : 0 < x) (n : ℕ) :
    IntegrableOn (fun t : ℝ => log t ^ n) (Ioo 0 x) := by
  let a : ℝ := 1/(n+1 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hp : -1 < -(a * n) := by
    unfold a
    field_simp
    linarith
  have hint := ((intervalIntegral.integrableOn_Ioo_rpow_iff hx).mpr hp)
    |>.mul_continuousOn_of_subset ((log_rpow_cont (x := x) ha).pow n)
      measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  refine hint.congr_fun (fun t ht => ?_) measurableSet_Ioo
  simp only [mul_pow, ← Real.rpow_mul_natCast ht.1.le, Real.rpow_neg ht.1.le]
  have hn := (Real.rpow_pos_of_pos ht.1 (a*n)).ne'
  field_simp

theorem h_int {x : ℝ} (hx : 0 < x) : IntegrableOn h (Ioo 0 x) := by
  have hc : IntegrableOn (fun _ : ℝ => 3*zetaTwo) (Ioo 0 x) :=
    ((intervalIntegrable_const (c := 3*zetaTwo) (a := 0) (b := x) (μ := volume)).1).mono_set
      Ioo_subset_Ioc_self
  have hi : IntegrableOn (fun t => 3*zetaTwo + (log t)^2/2) (Ioo 0 x) :=
    hc.integrable.add ((log_int hx 2).integrable.div_const 2)
  simp only [IntegrableOn, div_eq_mul_inv] at hi
  unfold IntegrableOn
  exact IntegrableOn.mul_continuousOn_of_subset hi
    (show ContinuousOn (fun t => (1+t)⁻¹) (Icc (0 : ℝ) x) from
      (continuousOn_const.add continuousOn_id).inv₀ fun _ ht =>
        (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne')
    measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

private theorem I_meas : Measurable I := by
  let f (x t : ℝ) := if t < x then d t else 0
  have mf : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (d_meas.comp measurable_snd) measurable_const
  have e : I = (fun x => ∫ t in Ioi (0 : ℝ), f x t) := by
    ext x
    have he : f x = (Iio x).indicator d := by ext t; simp [f, Set.indicator]
    rw [I, he, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  rw [e]
  exact mf.stronglyMeasurable.integral_prod_right.measurable

private theorem T_scale {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    (∫ t in Ioo (0 : ℝ) x, I (t/r)/t) = T (x/r) := by
  have e := intervalIntegral.inv_smul_integral_comp_div (a := (0 : ℝ)) (b := x)
    (fun u => I u/u) r
  rw [zero_div, intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_of_le (div_pos hx hr).le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, smul_eq_mul, ← integral_const_mul] at e
  refine (setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)).trans e
  have ht' := ht.1
  field_simp

/-- Averaging the primitive itself. Fubini absorbs the endpoint at zero
and gives the entire non-polynomial correction in one step. -/
theorem average_T {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun r => p r * T (x/r)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), p r * T (x/r)) = H x := by
  refine swap_nonneg measurableSet_Ioo (fun t r => p r * I (t/r) / t) h _ ?_ ?_ ?_ ?_
    (h_int hx) ?_
  · exact ((p_meas.comp measurable_snd).mul
      (I_meas.comp (measurable_fst.div measurable_snd))).div measurable_fst
  · exact fun t ht r _ => div_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (setIntegral_nonneg measurableSet_Ioo (fun _ hu => d_nonneg hu.1))) ht.1.le
  · exact fun t ht => (average_I ht.1).1.integrable.div_const t
  · intro t ht
    have ht' := ht.1
    rw [integral_div, (average_I ht').2, h]
    field_simp
  · intro r hr
    simp_rw [mul_div_assoc, integral_const_mul, T_scale hx (show 0 < r from hr)]

def logWeight (n : ℕ) (r : ℝ) := p r * log r ^ n

private theorem logWeight_lo (n : ℕ) : IntegrableOn (logWeight n) (Ioo 0 1) := by
  have hp : ContinuousOn p (Icc 0 1) :=
    ((continuousOn_const.add continuousOn_id).pow 2).inv₀ fun _ ht =>
      pow_ne_zero 2 (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne'
  exact ((log_int zero_lt_one n).mul_continuousOn_of_subset hp measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self).congr_fun (fun _ _ => mul_comm _ _) measurableSet_Ioo

theorem logWeight_fold (n : ℕ) :
    IntegrableOn (logWeight n) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), logWeight n r) =
      (1+(-1 : ℝ)^n) * ∫ r in Ioo (0 : ℝ) 1, logWeight n r := by
  have img : (fun t : ℝ => t⁻¹) '' Ioo 0 1 = Ioi 1 :=
    Subset.antisymm (Set.image_subset_iff.mpr (fun _ ht => one_lt_inv_iff₀.mpr ht))
      (fun t ht => ⟨t⁻¹, ⟨inv_pos.mpr (lt_trans zero_lt_one ht), inv_lt_one_of_one_lt₀ ht⟩,
        inv_inv t⟩)
  have der : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t => t⁻¹) (-(t^2)⁻¹) (Ioo 0 1) t :=
    fun t ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt
  have inj : InjOn (fun t : ℝ => t⁻¹) (Ioo 0 1) := inv_injective.injOn
  have hi : EqOn (fun t => |-(t^2)⁻¹| • logWeight n t⁻¹)
      (fun t => (-1 : ℝ)^n * logWeight n t) (Ioo 0 1) := by
    intro t ht
    have ht' := ht.1
    simp only [logWeight, p, smul_eq_mul, log_inv, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)), show (-log t)^n = (-1 : ℝ)^n * log t^n by rw [← mul_pow, neg_one_mul]]
    field_simp
    ring
  have hlow : IntegrableOn (logWeight n) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (logWeight_lo n)
  have hhigh : IntegrableOn (logWeight n) (Ioi 1) := by
    rw [← img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo der inj,
      integrableOn_congr_fun hi measurableSet_Ioo]
    exact (logWeight_lo n).integrable.const_mul _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlow hhigh, integral_Ioc_eq_integral_Ioo]
  refine ⟨hlow.union hhigh, ?_⟩
  rw [← img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der inj,
    setIntegral_congr_fun measurableSet_Ioo hi, integral_const_mul, add_mul, one_mul]

private theorem partial_cont :
    ContinuousOn (fun r : ℝ => (log r)^2 * r / (1+r)) (Icc 0 1) := by
  have h : ContinuousOn (fun r : ℝ => (log r)^2 * r) (Icc 0 1) := by
    refine ((log_rpow_cont (x := 1) (show (0 : ℝ) < 1/2 by norm_num)).pow 2).congr ?_
    intro r hr
    simp only [mul_pow, ← Real.rpow_mul_natCast hr.1]
    norm_num
  exact h.div (continuousOn_const.add continuousOn_id)
    (fun _ hr => (add_pos_of_pos_of_nonneg zero_lt_one hr.1).ne')

private theorem partial_der {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (log u)^2 * u / (1+u))
      (logWeight 2 r + 2 * (d r - kernel 1 r)) r := by
  have h₀ := hr.1
  have h₁ : r-1 ≠ 0 := (sub_neg.mpr hr.2).ne
  convert (((Real.hasDerivAt_log h₀.ne').pow 2).mul (hasDerivAt_id' r)).div
    ((hasDerivAt_id' r).const_add 1) (by dsimp; positivity) using 1
  simp only [Pi.mul_apply, Pi.pow_apply, logWeight, kernel, d, p, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem second_moment : (∫ r in Ioi (0 : ℝ), logWeight 2 r) = 2*zetaTwo := by
  have il := logWeight_lo 2
  have ik := kernel_lo zero_lt_one
  have isub : IntegrableOn (fun t => d t - kernel 1 t) (Ioo 0 1) := d_int.integrable.sub ik
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (il.integrable.add (isub.integrable.const_mul 2)))
  have ip := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    partial_cont (fun _ hr => partial_der hr) hint
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_add il (isub.integrable.const_mul 2), integral_const_mul, integral_sub d_int ik] at ip
  simp only [log_one, log_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, sub_zero] at ip
  have isq := square_identity
  rw [integral_sub (d_int.integrable.const_mul 2) ik, integral_const_mul] at isq
  rw [(logWeight_fold 2).2]
  unfold zetaTwo at *
  linear_combination 2 * ip - 4 * isq

/-- Closed form of the fixed-ratio double boundary. The parameter `c`
is the scalar normalization ζ₃. -/
def closedG (c y : ℝ) := (log y)^3/6 - zetaTwo * log y + 2*c - T (1/y)

private theorem weighted_cubic (a b c e : ℝ) :
    IntegrableOn (fun r => a * logWeight 3 r + b * logWeight 2 r +
      c * logWeight 1 r + e * p r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), a * logWeight 3 r + b * logWeight 2 r +
      c * logWeight 1 r + e * p r) = b * (2*zetaTwo) + e := by
  have i3 := (logWeight_fold 3).1.integrable.const_mul a
  have i2 := (logWeight_fold 2).1.integrable.const_mul b
  have i1 := (logWeight_fold 1).1.integrable.const_mul c
  have i0 := p_int.1.integrable.const_mul e
  have i32 : IntegrableOn (fun r => a * logWeight 3 r + b * logWeight 2 r) (Ioi 0) :=
    i3.add i2
  have i321 : IntegrableOn (fun r => a * logWeight 3 r + b * logWeight 2 r +
      c * logWeight 1 r) (Ioi 0) := i32.integrable.add i1
  refine ⟨i321.integrable.add i0, ?_⟩
  rw [integral_add i321 i0, integral_add i32 i1, integral_add i3 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    p_int.2, (logWeight_fold 3).2, (logWeight_fold 1).2, second_moment]
  ring

/-- The complete average of the Section 5 closed form, with absolute convergence.
This proof does not require differentiating with respect to a parameter under
the expectation. -/
theorem average_closedG (c : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun r => p r * closedG c (r/x)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), p r * closedG c (r/x)) = 2*c - (log x)^3/6 - H x := by
  let a : ℝ := 1/6
  let b : ℝ := -log x/2
  let k := (log x)^2/2 - zetaTwo
  let e := 2*c + zetaTwo * log x - (log x)^3/6
  let Q (r : ℝ) := a*logWeight 3 r + b*logWeight 2 r + k*logWeight 1 r + e*p r
  have hi : IntegrableOn Q (Ioi 0) := (weighted_cubic a b k e).1
  have he : EqOn (fun r => p r * closedG c (r/x)) (fun r => Q r - p r * T (x/r))
      (Ioi 0) := by
    intro r hr
    simp only [closedG, log_div (ne_of_gt hr) hx.ne', one_div, inv_div,
      Q, a, b, k, e, logWeight]
    ring
  rw [integrableOn_congr_fun he measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he,
    integral_sub hi (average_T hx).1, (average_T hx).2]
  refine ⟨hi.integrable.sub (average_T hx).1, ?_⟩
  unfold Q
  rw [(weighted_cubic a b k e).2]
  unfold b e
  ring

private theorem h_interval {x : ℝ} (hx : 0 < x) : IntervalIntegrable h volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (h_int hx))

private theorem H_as_interval {x : ℝ} (hx : 0 ≤ x) :
    H x = ∫ t in (0 : ℝ)..x, h t := by
  rw [H, intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]

theorem H_der {x : ℝ} (hx : 0 < x) : HasDerivAt H (h x) x := by
  have mh : Measurable h := by unfold h; fun_prop
  have hc : ContinuousAt h x :=
    (continuousAt_const.add (((continuousAt_log hx.ne').pow 2).div_const 2)).div
      (continuousAt_const.add continuousAt_id) (add_pos zero_lt_one hx).ne'
  exact (intervalIntegral.integral_hasDerivAt_right (h_interval hx)
    mh.stronglyMeasurable.stronglyMeasurableAtFilter hc).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono fun _ ht => H_as_interval ht.le)

theorem H_limit : Tendsto H (𝓝[>] 0) (𝓝 0) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (h_interval zero_lt_one) left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  have hc' : ContinuousOn H (Icc 0 1) := hc.congr (fun _ ht => H_as_interval ht.1)
  have hz : H 0 = 0 := by simp [H]
  simpa only [ContinuousWithinAt, hz] using
    (hc' 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)

/-- The expectation after averaging over the ratio of the two exponentials. -/
def meanG (c x : ℝ) := ∫ r in Ioi (0 : ℝ), p r * closedG c (r/x)

/-- Derivative in logarithmic scale, as a derivative in x divided by the
change of coordinate. -/
theorem meanG_der (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (meanG c)
      ((-(log x)^2/2 - x/(1+x) * (3*zetaTwo + (log x)^2/2))/x) x := by
  have hd := ((hasDerivAt_const x (2*c)).sub
    (((Real.hasDerivAt_log hx.ne').pow 3).div_const 6)).sub (H_der hx)
  have he : meanG c =ᶠ[𝓝 x] (fun t => 2*c - (log t)^3/6 - H t) :=
    (eventually_gt_nhds hx).mono (fun _ ht => (average_closedG c ht).2)
  convert hd.congr_of_eventuallyEq he using 1
  simp only [h, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

/-- The endpoint constant is `2*c`, without a dominated-limit assumption. -/
theorem meanG_endpoint (c : ℝ) :
    Tendsto (fun x => meanG c x + (log x)^3/6) (𝓝[>] 0) (𝓝 (2*c)) := by
  have hl : Tendsto (fun x => 2*c-H x) (𝓝[>] 0) (𝓝 (2*c)) := by
    simpa using H_limit.const_sub (2*c)
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [meanG, (average_closedG c (show 0 < x from hx)).2]
  ring

end
end LadderBox.Double
