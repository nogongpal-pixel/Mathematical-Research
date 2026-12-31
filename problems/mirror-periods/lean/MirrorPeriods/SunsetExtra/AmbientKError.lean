module

public import MirrorPeriods.SunsetExtra.AmbientKLimit
public import MirrorPeriods.SunsetExtra.AmbientEuler

/-!
# Reduction of the logarithmic Bessel identity to a homogeneous ODE
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology



def kFactor (z : ℂ) := Complex.log z / 2 + Real.eulerMascheroniConstant

def kError (z : ℂ) := besselS z - besselK z - kFactor z * besselI z

def kErrorD (z : ℂ) :=
  besselSD z - besselKD z - besselI z / 2 - kFactor z * besselID z

variable {z : ℂ}

theorem kDomain_ne (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  simp at hz

theorem kFactor_deriv (hz : 0 < z.re) :
    HasDerivAt kFactor (z⁻¹/2) z :=
  ((Complex.hasDerivAt_log (.inl hz)).div_const 2).add_const _

theorem kError_deriv (hz : 0 < z.re) :
    HasDerivAt kError (kErrorD z / z) z := by
  have hn := kDomain_ne hz
  convert! ((bessel_deriv true hn).sub (besselK_deriv hz)).sub
    ((kFactor_deriv hz).mul (bessel_deriv false hn)) using 1
  simp only [kErrorD, besselSD, besselI, besselID]
  ring

theorem kErrorD_deriv (hz : 0 < z.re) :
    HasDerivAt kErrorD (kError z) z := by
  have hn := kDomain_ne hz
  convert! (((besselSD_deriv hn).sub (besselKD_deriv hz)).sub
    ((bessel_deriv false hn).div_const 2)).sub
    ((kFactor_deriv hz).mul (besselID_deriv hn)) using 1
  simp only [kError, besselI, besselID]
  ring

theorem kApproach : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem kFactor_cancel {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) :
    Tendsto (fun u : ℝ => kFactor u * (f u - f 0)) (𝓝[>] 0) (𝓝 0) := by
  have ht := hf.continuousAt.tendsto.comp kApproach
  have hl := ((kLog_cancel hf).div_const 2).add
    ((ht.sub_const (f 0)).const_mul (Real.eulerMascheroniConstant:ℂ))
  rw [zero_div, sub_self, mul_zero, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [kFactor, Complex.ofReal_log hu.le, Function.comp_apply]
  ring

theorem kError_limit :
    Tendsto (fun u : ℝ => kError u) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((bessel_cont true).tendsto 0).comp kApproach
  have hl := ((ht.sub besselK_limit).sub_const (Real.eulerMascheroniConstant:ℂ)).sub
    (kFactor_cancel (bessel_analytic false 0).differentiableAt)
  rw [show besselSeries true 0 = 0 from besselS_zero,
    show besselSeries false 0 = 1 from besselI_zero, zero_sub, neg_neg, sub_self, sub_self] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [kError, kFactor, Complex.ofReal_log hu.le, Function.comp_apply]
  ring

theorem kErrorD_limit :
    Tendsto (fun u : ℝ => kErrorD u) (𝓝[>] 0) (𝓝 0) := by
  have hs := ((besselD_cont true).tendsto 0).comp kApproach
  have hi := (((bessel_cont false).tendsto 0).comp kApproach).div_const 2
  have hl := (((hs.sub besselKD_limit).sub hi).sub
    (kFactor_cancel (besselD_analytic false 0).differentiableAt))
  rw [show besselSeries false 0 = 1 from besselI_zero, besselD_zero, besselD_zero,
    zero_sub, ← neg_div, neg_neg, sub_self, sub_self] at hl
  simpa only [sub_zero] using! hl

theorem kError_analytic (hz : 0 < z.re) : AnalyticAt ℂ kError z := by
  refine DifferentiableOn.analyticAt ?_ (kDomain_open.mem_nhds hz)
  exact fun _ hw => (kError_deriv hw).differentiableAt.differentiableWithinAt

theorem kDomain_convex : Convex ℝ kDomain :=
  convex_halfSpace_gt Complex.reLm.isLinear 0

theorem kApproach_mem : ∀ᶠ u : ℝ in 𝓝[>] 0, (u:ℂ) ∈ kDomain :=
  self_mem_nhdsWithin

theorem kLimit_const {s : Set ℂ} {f : ℂ → ℂ} (ho : IsOpen s) (hc : Convex ℝ s)
    (he : ∀ᶠ u : ℝ in 𝓝[>] 0, (u:ℂ) ∈ s)
    (hd : ∀ z ∈ s, HasDerivAt f 0 z)
    (hl : Tendsto (fun u : ℝ => f u) (𝓝[>] 0) (𝓝 0))
    {w : ℂ} (hw : w ∈ s) : f w = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl ?_
  filter_upwards [he] with u hu
  exact ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (hd _ hz).deriv) hw hu

def kWronskian (z : ℂ) := besselI z * kErrorD z - besselID z * kError z

theorem kWronskian_deriv (hz : 0 < z.re) :
    HasDerivAt kWronskian 0 z := by
  have hn := kDomain_ne hz
  convert! ((bessel_deriv false hn).mul (kErrorD_deriv hz)).sub
    ((besselID_deriv hn).mul (kError_deriv hz)) using 1
  ring

theorem kWronskian_zero (hz : 0 < z.re) : kWronskian z = 0 := by
  refine kLimit_const kDomain_open kDomain_convex kApproach_mem
    (fun _ hw => kWronskian_deriv hw) ?_ hz
  have hi := ((bessel_cont false).tendsto 0).comp kApproach
  have hd := ((besselD_cont false).tendsto 0).comp kApproach
  simpa only [mul_zero, sub_zero] using!
    (hi.mul kErrorD_limit).sub (hd.mul kError_limit)

theorem kRatio_deriv (hz : 0 < z.re) (hi : besselI z ≠ 0) :
    HasDerivAt (kError / besselI) 0 z := by
  convert! (kError_deriv hz).div (bessel_deriv false (kDomain_ne hz)) hi using 1
  rw [show kErrorD z / z * besselSeries false z - kError z * (besselD false z / z) =
    kWronskian z / z by unfold kWronskian besselI besselID; ring]
  rw [kWronskian_zero hz, zero_div, zero_div]

theorem kError_zero (hz : 0 < z.re) : kError z = 0 := by
  have hi := ((bessel_cont false).tendsto 0).comp kApproach
  have hi₀ : besselSeries false 0 ≠ 0 := besselI_zero.trans_ne one_ne_zero
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((bessel_cont false).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hi₀))
  let s := kDomain ∩ Metric.ball 0 r
  have ho : IsOpen s := kDomain_open.inter Metric.isOpen_ball
  have hc : Convex ℝ s := kDomain_convex.inter (convex_ball _ _)
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, (u:ℂ) ∈ s :=
    kApproach_mem.and (kApproach.eventually (Metric.ball_mem_nhds 0 hr))
  have hd : ∀ w ∈ s, HasDerivAt (kError / besselI) 0 w :=
    fun _ hw => kRatio_deriv hw.1 (hb hw.2)
  have hl := kError_limit.div hi hi₀
  rw [zero_div] at hl
  obtain ⟨t,ht⟩ := he.exists
  have heq : kError =ᶠ[𝓝 (t:ℂ)] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds ht] with w hw
    have h : kError w / besselI w = 0 := kLimit_const ho hc he hd hl hw
    exact (div_eq_zero_iff.mp h).resolve_right (hb hw.2)
  have ha : AnalyticOnNhd ℂ kError kDomain := fun _ hw => kError_analytic hw
  exact ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    kDomain_convex.isPreconnected ht.1 heq hz

/-- Connection formula on the right half-plane, including its gamma constant. -/
theorem bessel_connection (hz : 0 < z.re) :
    besselS z = besselK z + kFactor z * besselI z := by
  have he := kError_zero hz
  unfold kError at he
  linear_combination he

end MirrorPeriods.Sunset