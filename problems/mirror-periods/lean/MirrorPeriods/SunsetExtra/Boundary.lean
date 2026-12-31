module

public import MirrorPeriods.SunsetExtra.Coordinate

/-!
# Boundary values and continuity on the enclosure
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {y : ℂ} {x : Angles n}

theorem rho_pos (n : ℕ) : 0 < rho n := Real.exp_pos _

theorem threshold_height (hn : 4 ≤ n) (x : Angles n) :
    1 + threshold n * (height x : ℂ) = ((1 - scaled x : ℝ) : ℂ) := by
  simp [height_split hn, threshold_mul hn]

theorem shield_slit_height (hn : 4 ≤ n) (hy : y ∈ shield n) (hx : scaled x < 1) :
    1 + y * (height x : ℂ) ∈ Complex.slitPlane := by
  rcases shield_cases hn hy with h|rfl
  · exact slit_height hn h x
  rw [threshold_height hn]
  exact Or.inl (sub_pos.mpr hx)

theorem Stieltjes_threshold (hn : 4 ≤ n) :
    Stieltjes n (threshold n) = (reciprocalMean n : ℂ) := by
  rw [Stieltjes,reciprocalMean,← integral_complex_ofReal]
  simp_rw [threshold_height hn,reciprocal,Complex.ofReal_inv]

theorem gap_log_integrable (hn : 4 ≤ n) :
    Integrable (fun x => Real.log (mass n - height x)) (torus n) := by
  refine (height_log_integrable (by omega : 2 ≤ n) (mass n)).congr ?_
  refine Eventually.of_forall fun x => ?_
  simp only [abs_sub_comm (height x),abs_of_nonneg (sub_nonneg.mpr (height_bound x)),mass]

theorem gap_log (hn : 4 ≤ n) (hx : scaled x < 1) :
    Real.log (1 - scaled x) = Real.log (mass n - height x) - Real.log (mass n) := by
  have ht : height x < mass n := (div_lt_one (mass_pos hn)).mp hx
  rw [← Real.log_div (sub_ne_zero.mpr ht.ne') (mass_pos hn).ne',sub_div,div_self (mass_pos hn).ne']
  rfl

theorem threshold_log_integrable (hn : 4 ≤ n) :
    Integrable (fun x => Real.log (1 - scaled x)) (torus n) := by
  refine ((gap_log_integrable hn).sub (integrable_const (Real.log (mass n)))).congr ?_
  filter_upwards [scaled_lt_ae hn] with x hx
  exact (gap_log hn hx).symm

theorem logAverage_threshold (hn : 4 ≤ n) :
    logAverage n (threshold n) = ↑(∫ x, Real.log (1 - scaled x) ∂torus n) := by
  rw [logAverage,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [threshold_height hn,Complex.ofReal_log (sub_nonneg.mpr (scaled_le x))]

theorem threshold_log_value (hn : 4 ≤ n) :
    ∫ x, Real.log (1 - scaled x) ∂torus n =
      (∫ x, Real.log (mass n - height x) ∂torus n) - Real.log (mass n) := by
  have h : Real.log (mass n) = ∫ _x, Real.log (mass n) ∂torus n := by simp
  conv_rhs => rhs; rw [h]
  rw [← integral_sub (gap_log_integrable hn) (integrable_const _)]
  apply integral_congr_ae
  filter_upwards [scaled_lt_ae hn] with x hx
  exact gap_log hn hx

theorem mirror_threshold (hn : 4 ≤ n) :
    mirror n (threshold n) = -(rho n : ℂ) := by
  rw [mirror,logAverage_threshold hn,threshold_log_value hn,← Complex.ofReal_neg,
    neg_sub, ← Complex.ofReal_exp,Real.exp_sub,Real.exp_log (mass_pos hn)]
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [threshold,rho,Real.exp_neg,mass]
  push_cast
  field_simp

private theorem norm_log_le {z : ℂ} (hz : z ≠ 0) :
    ‖Complex.log z‖ ≤ ‖z‖ + ‖z‖⁻¹ + Real.pi := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.log_im,Complex.log_re]
  apply add_le_add _ (Complex.abs_arg_le_pi _)
  rw [abs_le]
  have h := norm_pos_iff.mpr hz
  have hi := Real.log_le_self (inv_nonneg.mpr h.le)
  rw [Real.log_inv] at hi
  constructor <;> linarith [Real.log_le_self h.le, inv_nonneg.mpr h.le]

theorem logAverage_continuousOn (hn : 4 ≤ n) : ContinuousOn (logAverage n) (shield n) := by
  intro y hy
  refine tendsto_integral_filter_of_dominated_convergence (F := fun z x =>
    Complex.log (1 + z * (height x : ℂ))) (fun x => 200 + 199 * reciprocal x + Real.pi)
    ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ => (Measurable.clog (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [scaled_lt_ae hn] with x hx
    exact (norm_log_le (Complex.slitPlane_ne_zero (shield_slit_height hn hz hx))).trans
      (add_le_add (add_le_add (shield_upper hn hz x) (shield_inv_bound hn hz hx)) le_rfl)
  · exact ((integrable_const _).add ((reciprocal_integrable hn).const_mul _)).add
      (integrable_const _)
  filter_upwards [scaled_lt_ae hn] with x hx
  exact ContinuousAt.continuousWithinAt
    (ContinuousAt.clog (by fun_prop) (shield_slit_height hn hy hx))

theorem Stieltjes_continuousOn (hn : 4 ≤ n) : ContinuousOn (Stieltjes n) (shield n) := by
  intro y hy
  refine tendsto_integral_filter_of_dominated_convergence (F := fun z x =>
    (1 + z * (height x : ℂ))⁻¹) (fun x => 199 * reciprocal x)
    ?_ ?_ ((reciprocal_integrable hn).const_mul _) ?_
  · exact Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [scaled_lt_ae hn] with x hx
    simpa only [norm_inv] using shield_inv_bound hn hz hx
  filter_upwards [scaled_lt_ae hn] with x hx
  exact ContinuousAt.continuousWithinAt
    (ContinuousAt.inv₀ (by fun_prop) (Complex.slitPlane_ne_zero (shield_slit_height hn hy hx)))

theorem mirror_continuousOn (hn : 4 ≤ n) : ContinuousOn (mirror n) (shield n) := by
  exact continuousOn_id.mul (logAverage_continuousOn hn).neg.cexp

theorem mirrorSlope_continuousOn (hn : 4 ≤ n) :
    ContinuousOn (fun y => Complex.exp (-logAverage n y) * Stieltjes n y) (shield n) := by
  exact (logAverage_continuousOn hn).neg.cexp.mul (Stieltjes_continuousOn hn)

end MirrorPeriods.Sunset
