module

public import MirrorPeriods.SunsetExtra.Continuation

/-!
# Controlling a geometric remainder on the normalized enclosure
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Finset
variable {n j : ℕ} {z t : ℂ} {x : Angles n} {b : ℝ}

/-- The tilted step, unbounded at a single direction. -/
def gapRatio (x : Angles n) : ℝ := scaled x * reciprocal x

def geoArg (z : ℂ) (x : Angles n) : ℂ := (z-1) * (gapRatio x : ℂ)

def sourceDensity (z : ℂ) (x : Angles n) : ℂ := (scaled x:ℂ) / (1-z*(scaled x:ℂ))

def sourceSlope (n : ℕ) (z : ℂ) := ∫ x, sourceDensity z x ∂torus n

theorem reciprocal_nn (x : Angles n) : 0 ≤ reciprocal x := by
  exact inv_nonneg.mpr (sub_nonneg.mpr (scaled_le x))

theorem gapRatio_nn (x : Angles n) : 0 ≤ gapRatio x := by
  exact mul_nonneg (scaled_nn _) (reciprocal_nn _)

theorem gapRatio_le (x : Angles n) : gapRatio x ≤ reciprocal x := by
  exact mul_le_of_le_one_left (reciprocal_nn _) (scaled_le _)

theorem gapRatio_integrable (hn : 4 ≤ n) (hb : 1 ≤ b) (hb' : b < alpha n) :
    Integrable (fun x => (gapRatio x)^b) (torus n) := by
  apply (reciprocal_rpow_integrable hn hb hb').mono'
  · exact Measurable.aestronglyMeasurable (by unfold gapRatio reciprocal; fun_prop)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (gapRatio_nn _) _)]
  exact rpow_le_rpow (gapRatio_nn _) (gapRatio_le x) (zero_le_one.trans hb)

theorem geoArg_denom (hx : scaled x < 1) (z : ℂ) :
    (1-(scaled x:ℂ)) * (1-geoArg z x) = 1-z*(scaled x:ℂ) := by
  have h : (1:ℂ)-scaled x ≠ 0 := by exact_mod_cast (sub_pos.mpr hx).ne'
  simp only [geoArg,gapRatio,reciprocal,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_sub,Complex.ofReal_one]
  field_simp
  ring

theorem geoArg_lower (hn : 4 ≤ n) (hz : z ∈ cap) (hx : scaled x < 1) :
    1 ≤ 199 * ‖1-geoArg z x‖ := by
  have h := shield_lower hn ((cap_iff hn).mp hz) x
  rw [normalized_height hn,← geoArg_denom hx,norm_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hx.le),Complex.ofReal_one] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hx)
  linarith only [h]

private theorem geo_decay (ht : 1 ≤ 199 * ‖1-t‖) (hb : 1 ≤ b)
    (hj : (j:ℝ) ≤ b) (hj' : b < (j:ℝ)+1) :
    ‖t‖^j ≤ 200 * ‖t‖^(b-1) * ‖1-t‖ := by
  rcases le_total ‖t‖ 1 with h|h
  · have ht' : 1 ≤ 200*‖1-t‖ := by linarith
    rw [← Real.rpow_natCast,mul_comm 200,mul_assoc]
    exact (Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) h (by linarith)
      (by intros; linarith)).trans (le_mul_of_one_le_right (by positivity) ht')
  have ht' := norm_le_norm_add_norm_sub (1:ℂ) t
  rw [norm_one] at ht'
  have hh : ‖t‖ ≤ 200 * ‖1-t‖ := by linarith
  rw [← Real.rpow_natCast,mul_comm 200,mul_assoc]
  apply (Real.rpow_le_rpow_of_exponent_le h hj).trans
  simpa only [← rpow_add_one (zero_lt_one.trans_le h).ne',sub_add_cancel] using
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ ‖t‖^(b-1) by positivity))

theorem sourceDensity_ratio (hx : scaled x < 1) (z : ℂ) :
    sourceDensity z x = (gapRatio x:ℂ) / (1-geoArg z x) := by
  rw [sourceDensity,← geoArg_denom hx,← div_div]
  simp [gapRatio,reciprocal,div_eq_mul_inv]

def slopeTerm (i : ℕ) (z : ℂ) (x : Angles n) :=
  (z-1)^i * (gapRatio x:ℂ)^(i+1)

theorem sourceDensity_remainder (hn : 4 ≤ n) (hz : z ∈ cap)
    (hx : scaled x < 1) (j : ℕ) :
    sourceDensity z x - (∑ i ∈ range j, slopeTerm i z x) =
      (gapRatio x:ℂ) * (geoArg z x)^j / (1-geoArg z x) := by
  have ht : 1-geoArg z x ≠ 0 := by
    rw [← norm_pos_iff]
    linarith only [geoArg_lower hn hz hx]
  have he : (∑ i ∈ range j, slopeTerm i z x) =
      (gapRatio x:ℂ) * ∑ i ∈ range j, (geoArg z x)^i := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [slopeTerm,geoArg,mul_pow,pow_succ]
    ring
  rw [sourceDensity_ratio hx,he,eq_div_iff ht,sub_mul,div_mul_cancel₀ _ ht,
    mul_assoc,geom_sum_mul_neg]
  ring

theorem sourceDensity_bound (hn : 4 ≤ n) (hz : z ∈ cap) (hx : scaled x < 1)
    (hb : 1 ≤ b) (hj : (j:ℝ) ≤ b) (hj' : b < (j:ℝ)+1) :
    ‖sourceDensity z x - (∑ i ∈ range j, slopeTerm i z x)‖ ≤
      (200 * ‖z-1‖^(b-1)) * gapRatio x ^ b := by
  have ht := geoArg_lower hn hz hx
  have hp : 0 < ‖1-geoArg z x‖ := by linarith
  rw [sourceDensity_remainder hn hz hx,norm_div,norm_mul,norm_pow,
    Complex.norm_of_nonneg (gapRatio_nn _),div_le_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left (geo_decay ht hb hj hj') (gapRatio_nn x)).trans
  have hh : gapRatio x ^ b = gapRatio x ^ (b-1) * gapRatio x := by
    rw [← rpow_add_one' (gapRatio_nn _) (by linarith),sub_add_cancel]
  rw [hh,geoArg,norm_mul,Complex.norm_of_nonneg (gapRatio_nn _),
    Real.mul_rpow (norm_nonneg _) (gapRatio_nn _)]
  exact le_of_eq (by ring)

theorem sourceDensity_as (hn : 4 ≤ n) (z : ℂ) (x : Angles n) :
    sourceDensity z x = -((height x : ℂ) / (1 + threshold n * z * height x) * threshold n) := by
  have h : threshold n * (height x : ℂ) = -(scaled x : ℂ) := by
    have h := threshold_height hn x
    push_cast at h
    linear_combination h
  rw [sourceDensity,normalized_height hn,div_mul_eq_mul_div,mul_comm (height x:ℂ),h]
  rw [neg_div,neg_neg]

theorem sourceDensity_continuous (hn : 4 ≤ n) (hz : z ∈ cap) (hne : z ≠ 1) :
    Continuous (fun x : Angles n => sourceDensity z x) := by
  simp_rw [sourceDensity_as hn]
  exact ((cont_diffTerm hn (threshold_slit hn hz hne)).mul continuous_const).neg

theorem sourceLog_deriv (hn : 4 ≤ n) (z : ℂ) (hz : z ∈ cap) (hne : z ≠ 1) :
    HasDerivAt (sourceLog n) (sourceSlope n z) z := by
  simp only [sourceSlope,sourceDensity_as hn,integral_neg,integral_mul_const]
  simpa only [mul_one] using! ((logAverage_deriv hn (threshold_slit hn hz hne)).comp z
    ((hasDerivAt_id' z).const_mul (threshold n))).neg

theorem sourceB_relation (hn : 4 ≤ n) (hz : z ∈ cap) (hne : z ≠ 1) :
    sourceB n z = 1 + z * sourceSlope n z := by
  have h₁ : (1:ℂ) = ∫ _x, (1:ℂ) ∂torus n := by simp
  rw [sourceB,Stieltjes,sourceSlope,← integral_const_mul]
  conv_rhs => lhs; rw [h₁]
  rw [← integral_add (integrable_const _)
    ((int_torus (sourceDensity_continuous hn hz hne)).const_mul z)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hp := Complex.slitPlane_ne_zero (slit_height hn (threshold_slit hn hz hne) x)
  simp only [sourceDensity_as hn]
  field_simp
  ring

end MirrorPeriods.Sunset
