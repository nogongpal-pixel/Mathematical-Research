module

public import MirrorPeriods.SunsetExtra.AffineComparison

/-!
# The logarithm of the affine preimage
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {c : ℝ} {v : ℂ}

private def offset (x : Angles n) :=
  (1+(reciprocalMean n - 1)*(1-scaled x)) / reciprocalMean n

theorem affinePreimage_cap (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    affinePreimage n v ∈ cap := by
  exact wedge_subset_cap (by linarith only [hr.small]) (affinePreimage_wedge hn hv)

theorem affinePreimage_slit (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    threshold n * affinePreimage n v ∈ slit n := by
  exact threshold_slit hn (affinePreimage_cap hn hr hv) (wedge_ne (affinePreimage_wedge hn hv))

private theorem offset_pos (hn : 4 ≤ n) (x : Angles n) : 0 < offset x := by
  exact div_pos (zero_lt_one.trans_le (affineDenom_ge hn x)) (mean_pos hn)

private theorem offset_product (hn : 4 ≤ n) (v : ℂ) (x : Angles n) :
    1 + threshold n * affinePreimage n v * (height x:ℂ) =
      (offset x:ℂ) * (1 - v * (affineWalk x:ℂ)) := by
  have h : (1+(reciprocalMean n-1)*(1-scaled x):ℝ) ≠ 0 :=
    (zero_lt_one.trans_le (affineDenom_ge hn x)).ne'
  have h' : (1+((reciprocalMean n:ℂ)-1)*(1-(scaled x:ℂ))) ≠ 0 := by exact_mod_cast h
  have hm := mean_ne hn
  rw [normalized_height hn,affinePreimage,offset,affineWalk]
  push_cast
  field_simp
  ring

private theorem offset_log (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c)
    (x : Angles n) :
    Complex.log (1 + threshold n * affinePreimage n v * (height x:ℂ)) -
      Complex.log (1 + threshold n * affinePreimage n 0 * (height x:ℂ)) =
      Complex.log (1 - v * (affineWalk x:ℂ)) := by
  have h := Complex.slitPlane_ne_zero (slit_height hn (affinePreimage_slit hn hr hv) x)
  rw [offset_product hn] at h
  have hp := offset_pos hn x
  rw [offset_product hn,offset_product hn,zero_mul,sub_zero,mul_one,
    Complex.log_ofReal_mul hp (right_ne_zero_of_mul h),← Complex.ofReal_log hp.le,add_sub_cancel_left]

theorem modelLog_formula (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    modelLog n v = sourceLog n (affinePreimage n v) - sourceLog n (affinePreimage n 0) := by
  have hi := int_torus (cont_logTerm hn (affinePreimage_slit hn hr hv))
  have hj := int_torus (cont_logTerm hn (affinePreimage_slit hn hr (zero_wedge hr.pos)))
  rw [modelLog,torusLog,integral_neg,sourceLog,sourceLog,neg_sub_neg,logAverage,logAverage]
  rw [← neg_sub,← integral_sub hi hj]
  exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => (offset_log hn hr hv x).symm))

theorem modelLog_analytic (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    AnalyticOnNhd ℂ (modelLog n) (wedge c) := by
  intro v hv
  have h := sourceLog_analytic hn (affinePreimage_cap hn hr hv) (wedge_ne (affinePreimage_wedge hn hv))
  apply ((h.comp (affinePreimage_analytic n v)).sub
    (analyticAt_const (v := sourceLog n (affinePreimage n 0)))).congr
  exact ((wedge_open c).eventually_mem hv).mono fun _ h => (modelLog_formula hn hr h).symm

def regularInverse (hn : 4 ≤ n) (v : ℂ) :=
  jetInverse hn v + (reciprocalMean n:ℂ)⁻¹ *
    (logJet n (affinePreimage n v) - sourceLog n (affinePreimage n 0))

theorem regularInverse_analytic (hn : 4 ≤ n) :
    AnalyticAt ℂ (regularInverse hn) 1 := by
  exact (jetInverse_analytic hn).add (analyticAt_const.mul
    (((logJet_analytic n _).comp (affinePreimage_analytic n 1)).sub analyticAt_const))

theorem regularInverse_order (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => normalInverse n v + (reciprocalMean n:ℂ)⁻¹ * modelLog n v -
      regularInverse hn v) (beta n + 1/4) := by
  apply (affine_inverse_order hn hr).congr
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [regularInverse,logTail,modelLog_formula hn hr hv]
  ring

end MirrorPeriods.Sunset
