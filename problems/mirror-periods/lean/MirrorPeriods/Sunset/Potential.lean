module

public import MirrorPeriods.Sunset.TorusLog

/-!
# The endpoint potential of the sunset mirror coordinate

This module proves Maennel and Vanhove's condition (11.5) on the
original product of circles, with an explicit strict margin.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology
open Real


private theorem gap_ratio (v Y : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (hY : 1 ≤ Y) :
    |1 - v * Y| ≤ 1 - 2 * v + v * Y := by
  rw [abs_le]
  constructor <;> nlinarith

private theorem log_tangent {R v Y b : ℝ}
    (hR : 0 < R) (hR' : R ≤ 1 - 2 * v + v * Y)
    (hb : 0 < b) (he : b = 1 - 2227 / 65536 * v) :
    log R ≤ log b + v / b * (Y - 128845 / 65536) := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hR hb)
  rw [Real.log_div hR.ne' hb.ne'] at hl
  refine sub_le_iff_le_add'.mp (hl.trans ?_)
  field_simp
  linarith only [hR', he]

private theorem scalar_gap {q B u : ℝ} (h0 : 0 ≤ q) (hB : q < B)
    (hu : 0 ≤ u) (hv : u ≤ B) (hne : q ≠ u) :
    let v := 1 - u / B
    let b := 1 - 2227 / 65536 * v
    log |q - u| - log |q - B| ≤
      log b + v / b * ((1 - q / B)⁻¹ - 128845 / 65536) := by
  have hpos := h0.trans_lt hB
  have hq : 0 < 1 - q / B := sub_pos.mpr ((div_lt_one hpos).mpr hB)
  have hid : (q - u) / (q - B) = 1 - (1 - u / B) * (1 - q / B)⁻¹ := by
    have hx : q - B ≠ 0 := sub_ne_zero.mpr hB.ne
    field_simp
    ring
  intro v b
  have hv' : v ≤ 1 := sub_le_self _ (div_nonneg hu hpos.le)
  rw [← Real.log_div (abs_pos.mpr (sub_ne_zero.mpr hne)).ne'
    (abs_pos.mpr (sub_ne_zero.mpr hB.ne)).ne', ← abs_div]
  refine log_tangent (abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne)
    (sub_ne_zero.mpr hB.ne))) ?_ (by dsimp [b]; linarith only [hv']) rfl
  rw [hid]
  exact gap_ratio v _ (sub_nonneg.mpr ((div_le_one hpos).mpr hv)) hv'
    ((one_le_inv₀ hq).mpr (sub_le_self _ (div_nonneg h0 hpos.le)))

def logPotential (n : ℕ) (u : ℝ) := ∫ x, log |height x - u| ∂torus n

variable {n : ℕ} {u : ℝ}

theorem logPotential_top (n : ℕ) :
    logPotential n ((n : ℝ)^2) = ∫ x, log ((n : ℝ)^2 - height x) ∂torus n := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [abs_sub_comm (height x), abs_of_nonneg (sub_nonneg.mpr (height_bound x))]

/-- An explicit logarithmic margin against the right endpoint. -/
theorem potential_estimate (hn : 4 ≤ n) (hu : 0 ≤ u) (hv : u ≤ (n : ℝ)^2) :
    logPotential n u - logPotential n ((n : ℝ)^2) ≤
      log (1 - 2227 / 65536 * (1 - u / (n : ℝ)^2)) := by
  let v := 1 - u / (n : ℝ)^2
  let b := 1 - 2227 / 65536 * v
  have h2 : 2 ≤ n := by omega
  have hB : 0 < (n : ℝ)^2 := by exact_mod_cast (show 0 < n^2 by positivity)
  have hb : 0 < b := by dsimp [b, v]; linarith [div_nonneg hu hB.le]
  have ht : Integrable (fun x => v / b * (reciprocal x - 128845 / 65536)) (torus n) :=
    ((reciprocal_integrable hn).sub (integrable_const _)).const_mul _
  rw [logPotential, logPotential, ← integral_sub (height_log_integrable h2 u)
    (height_log_integrable h2 _)]
  refine (integral_mono_ae (g := fun x => log b + v / b * (reciprocal x - 128845 / 65536))
    ((height_log_integrable h2 u).sub (height_log_integrable h2 _))
    ((integrable_const _).add ht) ?_).trans ?_
  · filter_upwards [height_avoid h2 u, scaled_lt_ae hn] with x hx hs
    exact scalar_gap (sq_nonneg (‖walk x‖)) ((div_lt_one hB).mp hs) hu hv hx
  rw [integral_add (integrable_const _) ht, integral_const_mul,
    integral_sub (reciprocal_integrable hn) (integrable_const _), ← reciprocalMean]
  simp only [integral_const, probReal_univ, one_smul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (sub_nonneg.mpr ((div_le_one hB).mpr hv)) hb.le)
    (sub_nonpos.mpr (reciprocal_bound hn)))

/-- The endpoint maximizer is unique. -/
theorem potential_lt (hn : 4 ≤ n) (hu : 0 ≤ u) (hv : u < (n : ℝ)^2) :
    logPotential n u < logPotential n ((n : ℝ)^2) := by
  refine sub_neg.mp ((potential_estimate hn hu hv.le).trans_lt (Real.log_neg ?_ ?_))
  · linarith [div_nonneg hu (hu.trans hv.le)]
  · exact sub_lt_self _ (mul_pos (by norm_num)
      (sub_pos.mpr ((div_lt_one (hu.trans_lt hv)).mpr hv)))

/-- Condition (11.5), Maennel and Vanhove, arXiv 2610.10828v2, p. 44. -/
theorem condition_11_5 (hn : 4 ≤ n) (hu : 0 ≤ u) (hv : u ≤ (n : ℝ)^2) :
    (∫ x, Real.log |height x - u| ∂torus n) ≤
      ∫ x, Real.log ((n : ℝ)^2 - height x) ∂torus n := by
  rw [← logPotential_top, ← logPotential]
  exact hv.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (potential_lt hn hu h).le)

def rho (n : ℕ) := Real.exp (-(∫ x, Real.log ((n : ℝ)^2 - height x) ∂torus n))

def cutRadius (n : ℕ) :=
  sInf ((fun u => Real.exp (-logPotential n u)) '' Set.Icc 0 ((n : ℝ)^2))

/-- The infimum from (11.3) equals the proposed radius (11.6). -/
theorem cutRadius_eq_rho (hn : 4 ≤ n) : cutRadius n = rho n := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_, ⟨sq_nonneg _, le_rfl⟩, ?_⟩, ?_⟩
  · simp only [logPotential_top, rho]
  · rintro _ ⟨u, ⟨hu, hv⟩, rfl⟩
    exact Real.exp_le_exp.mpr (neg_le_neg (condition_11_5 hn hu hv))

end MirrorPeriods.Sunset
