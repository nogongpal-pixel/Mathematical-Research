module

public import MirrorPeriods.SunsetExtra.AmbientKError
public import MirrorPeriods.SunsetExtra.AmbientChart

/-!
# Decaying factors and integrable bounds across the primary singularity
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped Real


def kArg (n : ℕ) (z : ℂ) (u : ℝ × ℝ) := xyArg z u / (n:ℂ)^2

def kProduct (n j : ℕ) (z : ℂ) (u : ℝ × ℝ) :=
  besselI (kArg n z u)^(n-j) * besselK (kArg n z u)^j

def kIntegrand (n j : ℕ) (z : ℂ) (u : ℝ × ℝ) :=
  damp 1 u.1 * damp 1 u.2 * kProduct n j z u

def kTerm (n j : ℕ) (z : ℂ) := ∫ u, kIntegrand n j z u ∂quadrant

def kRate (n j : ℕ) (z : ℂ) := ((n-j:ℕ):ℝ) * spread z / n

def kMajorant (n : ℕ) (β p : ℝ) := (p*n^2/β)^p * kConst p

variable {n j : ℕ} {u : ℝ × ℝ} {z : ℂ} {β θ p : ℝ}

@[fun_prop] theorem besselK_meas : Measurable besselK := by
  have hm : Measurable (Function.uncurry (kCore 1)) := by
    unfold Function.uncurry kCore
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable.div_const (2:ℂ)

@[fun_prop] theorem kIntegrand_meas (n j : ℕ) (z : ℂ) :
    Measurable (kIntegrand n j z) := by
  unfold kIntegrand kProduct kArg xyArg besselI
  fun_prop

theorem kArg_re (n : ℕ) (z : ℂ) (u : ℝ × ℝ) :
    (kArg n z u).re = z.re * u.1 * u.2 / (n:ℝ)^2 := by
  rw [kArg, xyArg, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.re_mul_ofReal, Complex.re_mul_ofReal]

theorem kArg_pos (hn : 0 < n) (hz : 0 < z.re) (hu : 0 < u.1 ∧ 0 < u.2) :
    0 < (kArg n z u).re := by
  rw [kArg_re]
  obtain ⟨hx,hy⟩ := hu
  positivity

theorem kIntegrand_analytic (hn : 0 < n) (j : ℕ) (hz : 0 < z.re)
    (hu : 0 < u.1 ∧ 0 < u.2) : AnalyticAt ℂ (fun w => kIntegrand n j w u) z := by
  have ha : AnalyticAt ℂ (fun w => kArg n w u) z :=
    ((analyticAt_id.mul analyticAt_const).mul analyticAt_const).div_const
  exact analyticAt_const.mul
    ((((bessel_analytic false _).comp ha).pow _).mul
      (((besselK_analytic (kArg_pos hn hz hu)).comp_of_eq ha rfl).pow _))

theorem kI_bound (j : ℕ) (z : ℂ) (hu : 0 < u.1 ∧ 0 < u.2) :
    ‖besselI (kArg n z u)‖^(n-j) ≤ Real.exp (kRate n j z * (u.1+u.2)) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (bI_root_bound n (xyArg z u)) (n-j)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, kRate]
  have h := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (spread_scaled hu.1.le hu.2.le (le_refl (spread z)))
      (Nat.cast_nonneg n)) (Nat.cast_nonneg (α := ℝ) (n-j))
  unfold xyArg; convert! h using 1 <;> ring

theorem kK_bound (hn : 0 < n) (hp : 0 < p) (hβ : 0 < β)
    (hz : β ≤ z.re) (hu : 0 < u.1 ∧ 0 < u.2) :
    ‖besselK (kArg n z u)‖ ≤ kMajorant n β p * u.1^(-p) * u.2^(-p) := by
  obtain ⟨hx,hy⟩ := hu
  have ha : 0 < β*u.1*u.2/(n:ℝ)^2 := by positivity
  have he : β*u.1*u.2/(n:ℝ)^2 ≤ (kArg n z u).re := by rw [kArg_re]; gcongr
  refine (besselK_bound ha hp he).trans_eq ?_
  rw [kMajorant, Real.rpow_neg hx.le, Real.rpow_neg hy.le,
    show p/(β*u.1*u.2/(n:ℝ)^2) = (p*n^2/β)/u.1/u.2 by field_simp,
    Real.div_rpow (by positivity) hy.le, Real.div_rpow (by positivity) hx.le]
  ring

theorem kIntegrand_bound (hn : 0 < n) (hp : 0 < p) (hβ : 0 < β)
    (hz : β ≤ z.re) (hr : kRate n j z ≤ θ) (hu : 0 < u.1 ∧ 0 < u.2) :
    ‖kIntegrand n j z u‖ ≤
      kMajorant n β p ^ j * (powerMass (-p*j) (1-θ) u.1 * powerMass (-p*j) (1-θ) u.2) := by
  have h₁ := (kI_bound j z (n := n) hu).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hr (add_nonneg hu.1.le hu.2.le)))
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (kK_bound hn hp hβ hz hu) j
  rw [kIntegrand, kProduct, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    damp_norm Complex.one_re, damp_norm Complex.one_re, norm_one, one_mul, one_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le) (by positivity)).trans_eq ?_
  rw [powerMass, powerMass, Real.rpow_mul_natCast hu.1.le, Real.rpow_mul_natCast hu.2.le,
    mul_pow, mul_pow, ← mul_assoc (Real.exp (-u.1) * _),
    ← Real.exp_add, ← Real.exp_add]
  rw [show -u.1 + -u.2 + θ * (u.1+u.2) = -(1-θ)*u.1 + -(1-θ)*u.2 by ring,
    Real.exp_add]
  ring

theorem kRate_lt (hn : 0 < n) (j : ℕ) (hz : spread z < 1) :
    kRate n j z < 1 := by
  rw [kRate, div_lt_iff₀ (by positivity : 0 < (n:ℝ)), one_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n j)) (spread_nn _)) ?_
  exact mul_lt_of_lt_one_right (by positivity) hz

theorem kMajorant_exists (hn : 0 < n) (j : ℕ) (hβ : 0 < β) (hθ : θ < 1) :
    ∃ G : ℝ × ℝ → ℝ, Integrable G quadrant ∧ ∀ z : ℂ, β ≤ z.re → kRate n j z ≤ θ →
      ∀ u : ℝ × ℝ, 0 < u.1 ∧ 0 < u.2 → ‖kIntegrand n j z u‖ ≤ G u := by
  let p : ℝ := 1/((j:ℝ)+1)
  have hp : 0 < p := by unfold p; positivity
  have hq : -1 < -p*(j:ℝ) := by
    unfold p
    field_simp
    linarith
  have hi := powerMass_int hq (sub_pos.mpr hθ)
  exact ⟨_, (hi.mul_prod hi).const_mul (kMajorant n β p ^ j),
    fun _ hz hr _ hu => kIntegrand_bound hn hp hβ hz hr hu⟩

theorem kIntegrand_int (hn : 0 < n) (j : ℕ) (hz : 0 < z.re) (hs : spread z < 1) :
    Integrable (kIntegrand n j z) quadrant := by
  obtain ⟨_,hi,hb⟩ := kMajorant_exists hn j hz (kRate_lt hn j hs)
  exact hi.mono' (kIntegrand_meas n j z).aestronglyMeasurable
    (ae_quadrant.mono (hb z le_rfl le_rfl))

theorem kRate_tip (hn : 0 < n) (hj : 0 < j) : kRate n j 1 < 1 := by
  have he : spread 1 = 1 := by simpa using spread_sq 1
  rw [kRate, he, mul_one, div_lt_iff₀ (by positivity : 0 < (n:ℝ)), one_mul]
  exact_mod_cast Nat.sub_lt hn hj

theorem kTerm_analytic (hn : 0 < n) (hj : 0 < j) : AnalyticAt ℂ (kTerm n j) 1 := by
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (kRate_tip hn hj)
  have hc : Continuous (kRate n j) := by unfold kRate; fun_prop
  have hs : {z : ℂ | 1/2 < z.re ∧ kRate n j z < θ} ∈ 𝓝 (1:ℂ) :=
    inter_mem (Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 1/2 < (1:ℂ).re)))
      (hc.continuousAt.eventually (gt_mem_nhds hθ))
  obtain ⟨_,hi,hb⟩ := kMajorant_exists hn j (by norm_num : (0:ℝ) < 1/2) hθ'
  refine analytic_param_integral (F := kIntegrand n j) hs
    (fun z _ => (kIntegrand_meas n j z).aestronglyMeasurable) ?_ hi ?_
  · exact ae_quadrant.mono fun _ hu z hz =>
      kIntegrand_analytic hn j (lt_trans (by norm_num) hz.1) hu
  exact ae_quadrant.mono fun u hu z hz => hb z hz.1.le hz.2.le u hu

end MirrorPeriods.Sunset