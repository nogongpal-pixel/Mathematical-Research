module

public import MirrorPeriods.SunsetExtra.WeightedCauchy

/-!
# Domains with a corner at the distinguished boundary point
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Metric

/-- A disk enlarged past every point of the unit circle except one. -/
def wedge (c : ℝ) : Set ℂ := {z | ‖z‖ < 1 + c * ‖z-1‖}

/-- The unit closed disk with one removed. -/
def closedExceptOne : Set ℂ := {z | ‖z‖ ≤ 1 ∧ z ≠ 1}

variable {c b : ℝ} {z u : ℂ}

theorem wedge_open (c : ℝ) : IsOpen (wedge c) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem one_off_wedge (c : ℝ) : (1:ℂ) ∉ wedge c := by
  simp [wedge]

theorem zero_wedge (hc : 0 < c) : (0:ℂ) ∈ wedge c := by
  simp [wedge,show 0 < 1+c by linarith]

theorem closedExceptOne_subset (hc : 0 < c) : closedExceptOne ⊆ wedge c := by
  intro z hz
  exact hz.1.trans_lt (lt_add_of_pos_right _
    (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2))))

theorem ball_subset_closedExceptOne : ball (0:ℂ) 1 ⊆ closedExceptOne := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  exact ⟨hz.le,fun h => by simp [h] at hz⟩

theorem wedge_star (hc : 0 < c) (hc' : c ≤ 1) : StarConvex ℝ 0 (wedge c) := by
  apply (starConvex_iff_forall_pos (zero_wedge hc)).mpr
  intro z hz a t ha ht hat
  rw [smul_zero,zero_add]
  change ‖z‖ < 1+c*‖z-1‖ at hz
  change ‖t • z‖ < 1+c*‖t • z-1‖
  have ht' : t < 1 := by linarith
  have he : t • (z-1) = (t • z - 1) + (1-(t:ℂ)) := by
    simp only [Complex.real_smul]
    ring
  have hh := norm_add_le (t • z - 1) (1-(t:ℂ))
  rw [← he,norm_smul,Real.norm_of_nonneg ht.le,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr ht'.le)] at hh
  push_cast at hh
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  linarith only [mul_lt_mul_of_pos_left hz ht,mul_le_mul_of_nonneg_left hh hc.le,
    mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr ht'.le)]

theorem wedge_preconnected (hc : 0 < c) (hc' : c ≤ 1) : IsPreconnected (wedge c) :=
  ((wedge_star hc hc').isPathConnected (zero_wedge hc)).isConnected.isPreconnected

theorem wedge_absorb {a : ℝ} (hc : 0 < c) (hb : b*(1+c) < c-a)
    (hz : ‖z‖ ≤ 1+a*‖z-1‖) (hne : z ≠ 1) :
    closedBall z (b*‖z-1‖) ⊆ wedge c := by
  intro u hu
  change ‖u‖ < 1+c*‖u-1‖
  have h₁ := norm_le_norm_add_norm_sub z u
  have h₂ := dist_triangle z u (1:ℂ)
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hu
  simp only [dist_eq_norm] at h₂
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  linarith only [h₁,hu,hz,mul_le_mul_of_nonneg_left h₂ hc.le,
    mul_le_mul_of_nonneg_left hu hc.le,mul_lt_mul_of_pos_right hb hp]

theorem wedge_collar (hc : 0 < c) (hc' : c ≤ 1) (hz : z ∈ closedExceptOne) :
    closedBall z (c/4*‖z-1‖) ⊆ wedge c := by
  refine wedge_absorb (a := 0) hc ?_ (by simpa using hz.1) hz.2
  nlinarith

theorem collar_upper (hb : b ≤ 1) (hu : u ∈ closedBall z (b*‖z-1‖)) :
    ‖u-1‖ ≤ 2 * ‖z-1‖ := by
  rw [mem_closedBall,dist_eq_norm] at hu
  have h := dist_triangle u z (1:ℂ)
  simp only [dist_eq_norm] at h
  linarith only [h,hu,mul_le_mul_of_nonneg_right hb (norm_nonneg (z-1))]

theorem eventually_collar {P : ℂ → Prop} (hb : b ≤ 1) (h : ∀ᶠ u in 𝓝 (1:ℂ), P u) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ u ∈ closedBall z (b*‖z-1‖), P u := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) (half_pos hr)] with z hz
  intro u hu
  rw [mem_ball,dist_eq_norm] at hz
  apply hs
  rw [dist_eq_norm]
  exact (collar_upper hb hu).trans_lt (by linarith)

end MirrorPeriods.Sunset
