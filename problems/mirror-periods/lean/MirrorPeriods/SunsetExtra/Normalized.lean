module

public import MirrorPeriods.SunsetExtra.Cap

/-!
# Normalizing the source and target at their branch point
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Set Metric

def imageTip (n : ℕ) : ℂ := -(rho n : ℂ)

def sourceLog (n : ℕ) (z : ℂ) := -logAverage n (threshold n * z)

def sourceB (n : ℕ) (z : ℂ) := Stieltjes n (threshold n * z)

def normal (n : ℕ) (z : ℂ) := mirror n (threshold n * z) / imageTip n

def normalInverse (n : ℕ) (v : ℂ) := mirrorInverse n (imageTip n * v) / threshold n

def normalSlope (n : ℕ) (z : ℂ) :=
  Complex.exp (sourceLog n z) * sourceB n z * threshold n / imageTip n

variable {n : ℕ} {z v : ℂ}

theorem imageTip_ne (n : ℕ) : imageTip n ≠ 0 := by
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (rho_pos n).ne')

theorem imageTip_norm (n : ℕ) : ‖imageTip n‖ = rho n := by
  rw [imageTip,norm_neg,Complex.norm_of_nonneg (rho_pos n).le]

theorem threshold_ne (hn : 4 ≤ n) : threshold n ≠ 0 := by
  simp [threshold,mass_ne hn]

theorem mean_ne (hn : 4 ≤ n) : (reciprocalMean n:ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (mean_pos hn).ne'

theorem threshold_slit (hn : 4 ≤ n) (hz : z ∈ cap) (hne : z ≠ 1) :
    threshold n * z ∈ slit n := by
  apply (shield_cases hn ((cap_iff hn).mp hz)).resolve_right
  exact fun h => hne (mul_left_cancel₀ (threshold_ne hn) (h.trans (mul_one _).symm))

theorem normalized_height (hn : 4 ≤ n) (z : ℂ) (x : Angles n) :
    1 + threshold n * z * (height x : ℂ) = 1 - z * (scaled x:ℂ) := by
  have h := threshold_height hn x
  push_cast at h
  rw [mul_comm (threshold n),mul_assoc]
  linear_combination z * h

theorem sourceLog_torus (hn : 4 ≤ n) :
    sourceLog n = torusLog (scaled (n := n)) := by
  funext z
  simp [sourceLog,logAverage,torusLog,normalized_height hn,integral_neg]

theorem sourceLog_analytic (hn : 4 ≤ n) (hz : z ∈ cap) (hne : z ≠ 1) :
    AnalyticAt ℂ (sourceLog n) z := by
  have h : AnalyticAt ℂ (logAverage n) (threshold n * z) := by
    refine DifferentiableOn.analyticAt ?_ ((slit_open n).mem_nhds (threshold_slit hn hz hne))
    exact fun _ hu => (logAverage_deriv hn hu).differentiableAt.differentiableWithinAt
  exact (h.comp (analyticAt_const.mul analyticAt_id)).neg

theorem sourceLog_continuous (hn : 4 ≤ n) : ContinuousOn (sourceLog n) cap := by
  exact ((logAverage_continuousOn hn).comp (continuousOn_const.mul continuousOn_id)
    (fun _ h => (cap_iff hn).mp h)).neg

theorem sourceB_continuous (hn : 4 ≤ n) : ContinuousOn (sourceB n) cap := by
  exact (Stieltjes_continuousOn hn).comp (continuousOn_const.mul continuousOn_id)
    (fun _ h => (cap_iff hn).mp h)

theorem sourceB_one (hn : 4 ≤ n) : sourceB n 1 = (reciprocalMean n : ℂ) := by
  rw [sourceB,mul_one,Stieltjes_threshold hn]

theorem normal_continuous (hn : 4 ≤ n) : ContinuousOn (normal n) cap := by
  exact ((mirror_continuousOn hn).comp (continuousOn_const.mul continuousOn_id)
    (fun _ h => (cap_iff hn).mp h)).div_const _

theorem normalSlope_continuous (hn : 4 ≤ n) : ContinuousOn (normalSlope n) cap := by
  exact (((sourceLog_continuous hn).cexp.mul (sourceB_continuous hn)).mul continuousOn_const).div_const _

theorem normal_deriv (hn : 4 ≤ n) (z : ℂ) (hz : z ∈ cap) (hne : z ≠ 1) :
    HasDerivAt (normal n) (normalSlope n z) z := by
  simpa only [mul_one] using! ((mirror_deriv hn (threshold_slit hn hz hne)).comp z
    ((hasDerivAt_id' z).const_mul (threshold n))).div_const (imageTip n)

theorem normal_one (hn : 4 ≤ n) : normal n 1 = 1 := by
  rw [normal,mul_one,show mirror n (threshold n) = imageTip n from mirror_threshold hn,div_self (imageTip_ne n)]

theorem normalSlope_one (hn : 4 ≤ n) : normalSlope n 1 = (reciprocalMean n:ℂ) := by
  rw [normalSlope,sourceB_one hn,div_eq_iff (imageTip_ne n)]
  rw [← show mirror n (threshold n) = imageTip n from mirror_threshold hn,mirror,sourceLog,mul_one]
  ring

theorem normal_formula (hn : 4 ≤ n) (z : ℂ) :
    normal n z = z * Complex.exp (sourceLog n z - sourceLog n 1) := by
  rw [normal,← show mirror n (threshold n) = imageTip n from mirror_threshold hn,
    mirror,mirror,sourceLog,sourceLog,mul_one,Complex.exp_sub]
  have ht := threshold_ne hn
  field_simp

theorem normal_upper (hn : 4 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ cap, ‖normal n z - 1‖ ≤ C * ‖z-1‖ := by
  obtain ⟨C,hC⟩ := cap_compact.exists_bound_of_continuousOn (normalSlope_continuous hn)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z hz => ?_⟩
  have h := cap_mean_value hz (normal_continuous hn) (normal_deriv hn)
    (fun u hu _ _ => (hC u hu).trans (le_max_right 1 C))
  simpa only [normal_one hn] using h

theorem normal_lower (hn : 4 ≤ n) :
    ∀ᶠ z in 𝓝[cap] (1:ℂ), ‖z-1‖ ≤ 2 * ‖normal n z - 1‖ := by
  have h := cap_linearization (normal_continuous hn) (normalSlope_continuous hn)
    (normal_deriv hn) (show 0 < (1:ℝ)/2 by norm_num)
  filter_upwards [h] with z hz
  rw [normal_one hn,normalSlope_one hn] at hz
  have hh := norm_le_norm_add_norm_sub (normal n z - 1) ((reciprocalMean n:ℂ) * (z-1))
  rw [norm_mul,Complex.norm_of_nonneg (mean_pos hn).le] at hh
  linarith only [hz,hh,mul_le_mul_of_nonneg_right (reciprocal_ge hn) (norm_nonneg (z-1))]

end MirrorPeriods.Sunset
