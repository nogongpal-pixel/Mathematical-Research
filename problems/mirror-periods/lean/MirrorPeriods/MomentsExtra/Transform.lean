module

public import MirrorPeriods.MomentsExtra.Taylor
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Holomorphic Stieltjes transforms and their Taylor coefficients
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def resolv (z : ℂ) (u : ℝ) := (1 - z * u)⁻¹

variable {z : ℂ} {u : ℝ}

theorem slit_ne (hz : z ∈ slit) (hu : u ∈ U) : (1 : ℂ) - z*u ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re, Complex.sub_im, Complex.one_im,
    Complex.mul_im, zero_add, Complex.zero_im] at hr hi
  have hn : u ≠ 0 := by
    rintro rfl
    simp at hr
  rcases hz with hz | hz
  · have hp := lt_of_le_of_ne hu.1 (Ne.symm hn)
    nlinarith only [hr, mul_lt_mul_of_pos_right hz hp, hu.2]
  exact mul_ne_zero hz hn (sub_eq_zero.mp hi).symm

theorem resolv_im (z : ℂ) (u : ℝ) :
    (resolv z u).im = z.im * u / Complex.normSq (1-z*u) := by
  simp [resolv, Complex.inv_im]

theorem resolv_re (z : ℂ) (u : ℝ) :
    (resolv z u).re = (1-z.re * u) / Complex.normSq (1-z*u) := by
  simp [resolv, Complex.inv_re]

theorem resolv_cont (hz : z ∈ slit) : ContinuousOn (resolv z) U := by
  exact (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
    fun _ hu => slit_ne hz hu

theorem resolv_bound (hz : z ∈ slit) :
    ∃ s ∈ 𝓝 z, s ⊆ slit ∧ ∃ M : ℝ, ∀ y ∈ s, ∀ u ∈ U, ‖resolv y u‖ ≤ M := by
  obtain ⟨δ, hδ, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (slit_open.mem_nhds hz)
  have hc : ContinuousOn (fun x : ℂ × ℝ => resolv x.1 x.2)
      (Metric.closedBall z δ ×ˢ U) := by
    exact (continuous_const.sub (continuous_fst.mul
      (Complex.continuous_ofReal.comp continuous_snd))).continuousOn.inv₀
      (fun x hx => slit_ne (hs hx.1) hx.2)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨_, Metric.closedBall_mem_nhds _ hδ, hs, M, fun y hy u hu => hM (y,u) ⟨hy, hu⟩⟩

theorem resolv_deriv (hz : z ∈ slit) (hu : u ∈ U) :
    HasDerivAt (fun y => resolv y u) (↑u * (resolv z u)^2) z := by
  have h := (((hasDerivAt_id' z).mul_const (u : ℂ)).const_sub 1).inv (slit_ne hz hu)
  simpa only [one_mul, neg_neg, resolv, inv_pow, div_eq_mul_inv] using! h

variable {α : Type*} [MeasurableSpace α]

structure Axis (x : α → ℝ) : Prop where
  meas : Measurable x
  mem : ∀ a, x a ∈ U

def stieltjes (μ : Measure α) (x f : α → ℝ) (z : ℂ) :=
  ∫ a, (f a:ℂ) * resolv z (x a) ∂μ

variable {μ : Measure α} {x f : α → ℝ}

theorem Axis.meas_resolv (hx : Axis x) (z : ℂ) :
    Measurable (fun a => resolv z (x a)) :=
  (measurable_const.sub
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hx.meas))).inv

theorem Axis.integrable (hx : Axis x) (hf : Integrable f μ) (hz : z ∈ slit) :
    Integrable (fun a => (f a:ℂ) * resolv z (x a)) μ := by
  obtain ⟨s, hs, _, M, hM⟩ := resolv_bound hz
  refine (hf.norm.mul_const M).mono'
    (hf.ofReal.aestronglyMeasurable.mul (hx.meas_resolv z).aestronglyMeasurable)
    (ae_of_all _ fun a => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hM _ (mem_of_mem_nhds hs) _ (hx.mem a)) (norm_nonneg _)

theorem Axis.bound (hx : Axis x) (a : α) : ‖x a‖ ≤ 1 :=
  (Real.norm_of_nonneg (hx.mem a).1).trans_le (hx.mem a).2

theorem Axis.integrable_mul (hx : Axis x) (hf : Integrable f μ) :
    Integrable (fun a => f a * x a) μ := by
  refine hf.norm.mono'
    (hf.aestronglyMeasurable.mul hx.meas.aestronglyMeasurable) (ae_of_all _ fun a => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hx.bound a)

theorem Axis.hasDeriv (hx : Axis x) (hf : Integrable f μ) (hz : z ∈ slit) :
    HasDerivAt (stieltjes μ x f)
      (∫ a, (f a:ℂ) * (x a * (resolv z (x a))^2) ∂μ) z := by
  obtain ⟨s, hs, hsl, M, hM⟩ := resolv_bound hz
  have hm : ∀ᶠ y in 𝓝 z, AEStronglyMeasurable (fun a => (f a:ℂ) * resolv y (x a)) μ :=
    (eventually_mem_set.mpr (slit_open.mem_nhds hz)).mono fun _ hy => (hx.integrable hf hy).aestronglyMeasurable
  have hd := hf.ofReal (𝕜 := ℂ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun y a => (f a:ℂ) * (x a * (resolv y (x a))^2)) hs hm
    (hx.integrable hf hz) ?_ ?_ (hf.norm.mul_const (M^2)) ?_).2
  · exact hd.aestronglyMeasurable.mul
      (((Complex.continuous_ofReal.measurable.comp hx.meas).mul
        ((hx.meas_resolv z).pow_const 2)).aestronglyMeasurable)
  · refine ae_of_all _ fun a y hy => ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (sq_nonneg _) (hx.bound a)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hM _ hy _ (hx.mem a)) 2)) (norm_nonneg _)
  exact ae_of_all _ fun a y hy => (resolv_deriv (hsl hy) (hx.mem a)).const_mul _

theorem Axis.analytic (hx : Axis x) (hf : Integrable f μ) :
    AnalyticOnNhd ℂ (stieltjes μ x f) slit :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (hx.hasDeriv hf hz).differentiableAt.differentiableWithinAt) slit_open

@[simp] theorem stieltjes_zero (μ : Measure α) (x f : α → ℝ) :
    stieltjes μ x f 0 = ((∫ a, f a ∂μ : ℝ) : ℂ) := by
  simp [stieltjes, resolv, integral_complex_ofReal]

theorem Axis.shift (hx : Axis x) (hf : Integrable f μ) (hz : z ∈ slit) :
    stieltjes μ x f z = ((∫ a, f a ∂μ : ℝ) : ℂ) +
      z * stieltjes μ x (fun a => f a * x a) z := by
  erw [stieltjes, stieltjes, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (hf.ofReal (𝕜 := ℂ))
      ((hx.integrable (hx.integrable_mul hf) hz).const_mul z)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [Complex.ofReal_mul, resolv]
  field_simp [slit_ne hz (hx.mem a)]
  ring!

theorem Axis.taylor_shift (hx : Axis x) (hf : Integrable f μ) :
    taylorPS (stieltjes μ x f) = C ((∫ a, f a ∂μ : ℝ) : ℂ) +
      X * taylorPS (stieltjes μ x (fun a => f a * x a)) := by
  have h := hx.analytic (hx.integrable_mul hf) _ zero_mem_slit
  have he : stieltjes μ x f =ᶠ[𝓝 0] fun z =>
      ((∫ a, f a ∂μ : ℝ) : ℂ) + id z * stieltjes μ x (fun a => f a * x a) z :=
    (eventually_mem_set.mpr (slit_open.mem_nhds zero_mem_slit)).mono fun _ => hx.shift hf
  rw [taylor_congr he, taylor_add analyticAt_const (analyticAt_id.fun_mul h)]
  rw [taylor_const, taylor_mul analyticAt_id h, taylor_id]

theorem Axis.taylor_coeff (hx : Axis x) (hf : Integrable f μ) (m : ℕ) :
    coeff m (taylorPS (stieltjes μ x f)) = ((∫ a, f a * (x a)^m ∂μ : ℝ) : ℂ) := by
  induction m generalizing f with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ m ih =>
  rw [hx.taylor_shift hf, map_add, coeff_C, coeff_succ_X_mul, ih (hx.integrable_mul hf)]
  simp [pow_succ', mul_assoc]

theorem axis_unit : Axis (fun x : U => (x:ℝ)) :=
  ⟨measurable_subtype_coe, fun x => x.2⟩

theorem axis_logistic : Axis logistic :=
  ⟨logistic_continuous.measurable, fun x =>
    ⟨(logistic_inside x).pos.le, (logistic_inside x).lt.le⟩⟩

def generating (μ : ProbabilityMeasure U) :=
  stieltjes (μ : Measure U) (fun x : U => (x:ℝ)) 1

theorem generating_eq (μ : ProbabilityMeasure U) (z : ℂ) :
    generating μ z = ∫ x : U, resolv z (x:ℝ) ∂μ := by
  simp [generating, stieltjes]

theorem analytic_generating (μ : ProbabilityMeasure U) :
    AnalyticOnNhd ℂ (generating μ) slit :=
  axis_unit.analytic (integrable_const _)

theorem Represents.taylor {a : PS} {ν : ProbabilityMeasure U} (h : Represents a ν) :
    taylorPS (generating ν) = complexify a := by
  refine PowerSeries.ext fun m => ?_
  rw [generating, axis_unit.taylor_coeff (f := 1) (integrable_const _), coeff_complexify, h m]
  simp

end MirrorPeriods.Moments
