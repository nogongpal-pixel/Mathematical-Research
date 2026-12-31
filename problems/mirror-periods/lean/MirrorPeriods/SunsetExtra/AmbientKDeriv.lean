module

public import MirrorPeriods.SunsetExtra.AmbientKBound

/-!
# The modified Bessel equation from differentiation under the integral sign
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped Real


variable {x : ℝ} {z : ℂ}

theorem kCore_deriv (j : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t => kCore j t x) (-kCore (j+1) z x) z := by
  convert! ((((hasDerivAt_id' z).div_const (x:ℂ)).const_sub (-↑x)).cexp.div_const
    ((x:ℂ)^j)) using 1
  rw [kCore, pow_succ]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem kCore_real_deriv (z : ℂ) (hx : 0 < x) :
    HasDerivAt (kCore 0 z) (z * kCore 2 z x - kCore 0 z x) x := by
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd := (hasDerivAt_id' x).ofReal_comp
  simp only [kCore, pow_zero, div_one]
  convert! (hd.neg.sub ((hasDerivAt_const x z).div hd hn)).cexp using 1
  · funext t; simp [kCore]
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.div_apply, Complex.ofReal_one]
  field_simp
  ring

theorem kIntegral_deriv (j : ℕ) (hz : 0 < z.re) :
    HasDerivAt (kIntegral j) (-kIntegral (j+1) z) z := by
  let p : ℝ := (↑(j+1):ℝ)+1
  have hp : 0 < p := by unfold p; positivity
  have hs : {w : ℂ | z.re / 2 < w.re} ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (half_lt_self hz))
  have hi := powerMass_int (q := p-↑(j+1)) (by unfold p; linarith) zero_lt_one
  let F (w : ℂ) (x : ℝ) := -kCore (j+1) w x
  have hb : ∀ᵐ x ∂posAxis, ∀ w : ℂ, w ∈ {w : ℂ | z.re / 2 < w.re} →
      ‖F w x‖ ≤ (p/(z.re/2))^p * powerMass (p-↑(j+1)) 1 x := by
    filter_upwards [ae_posAxis] with t ht w hw
    rw [show F w t = -kCore (j+1) w t from rfl, norm_neg]
    exact kCore_bound (j+1) (half_pos hz) hp (le_of_lt hw) ht
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kCore j) (F' := F) hs
    (Eventually.of_forall fun _ => (kCore_meas _ _).aestronglyMeasurable)
    (kCore_int j hz) ((kCore_meas _ _).neg.aestronglyMeasurable) hb
    (hi.const_mul ((p/(z.re/2))^p)) (ae_of_all _ fun x w _ => kCore_deriv j w x)).2
  simpa only [kIntegral, F, integral_neg] using! h

theorem kIntegral_ibp (hz : 0 < z.re) :
    z * kIntegral 2 z = kIntegral 0 z := by
  have hi := ((kCore_int 2 hz).const_mul z).sub (kCore_int 0 hz)
  have he := integral_Ioi_deriv_mul_eq_sub (u := kCore 0 z)
    (u' := fun x => z*kCore 2 z x - kCore 0 z x) (v := 1) (v' := 0)
    (fun _ hx => kCore_real_deriv z hx) (fun x _ => hasDerivAt_const x (1:ℂ))
    (by simpa only [mul_one, mul_zero, add_zero] using! hi)
    (by rw [mul_one]; exact kCore_zero hz) (by rw [mul_one]; exact kCore_top hz)
  simp only [Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, add_zero, sub_zero] at he
  rw [integral_sub ((kCore_int 2 hz).const_mul z) (kCore_int 0 hz), integral_const_mul] at he
  exact sub_eq_zero.mp he

def besselKD (z : ℂ) := -kIntegral 0 z / 2

theorem besselK_deriv (hz : 0 < z.re) :
    HasDerivAt besselK (besselKD z / z) z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  convert! (kIntegral_deriv 1 hz).div_const 2 using 1
  rw [besselKD, ← kIntegral_ibp hz]
  field_simp

theorem besselKD_deriv (hz : 0 < z.re) :
    HasDerivAt besselKD (besselK z) z := by
  convert! (kIntegral_deriv 0 hz).neg.div_const 2 using 1
  simp [besselK]

def kDomain := {z : ℂ | 0 < z.re}

theorem kDomain_open : IsOpen kDomain := isOpen_lt continuous_const Complex.continuous_re

theorem besselK_analytic (hz : 0 < z.re) : AnalyticAt ℂ besselK z := by
  refine DifferentiableOn.analyticAt ?_ (kDomain_open.mem_nhds hz)
  exact fun _ hw => (besselK_deriv hw).differentiableAt.differentiableWithinAt

theorem kIntegral_zero_limit :
    Tendsto (fun u : ℝ => kIntegral 0 u) (𝓝[>] 0) (𝓝 1) := by
  have he : (∫ x, (Real.exp (-x):ℂ) ∂posAxis) = 1 := by
    rw [integral_complex_ofReal, posAxis, integral_exp_neg_Ioi]; simp
  have hi : Integrable (fun x => Real.exp (-x)) posAxis := by
    have h := powerMass_int (q := 0) (by norm_num) zero_lt_one
    unfold powerMass at h
    simpa using h
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun u : ℝ => kCore 0 u) (fun x => Real.exp (-x))
    (Eventually.of_forall fun _ => (kCore_meas _ _).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    filter_upwards [ae_posAxis] with x hx
    rw [kCore_norm 0 u hx, pow_zero, div_one, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
  filter_upwards [ae_posAxis] with x hx
  have h : Continuous (fun u : ℝ => kCore 0 u x) := by unfold kCore; fun_prop
  simpa [kCore, Complex.ofReal_exp] using! (h.continuousWithinAt (s := Set.Ioi 0)
    (x := (0:ℝ))).tendsto

theorem besselKD_limit : Tendsto (fun u : ℝ => besselKD u) (𝓝[>] 0) (𝓝 (-1/2)) :=
  kIntegral_zero_limit.neg.div_const 2

end MirrorPeriods.Sunset