module

public import MirrorPeriods.SunsetExtra.GapRatio

/-!
# The Taylor jet at the corner and a fractional-power remainder estimate
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Finset

/-- A fractional exponent just below the singularity. -/
def beta (n : ℕ) := alpha n - 1/8

def cutOrder (n : ℕ) := ⌊beta n⌋₊

def jetCoeff (n i : ℕ) : ℂ := ∫ x, (gapRatio x : ℂ)^(i+1) ∂torus n

def slopeJet (n : ℕ) (z : ℂ) :=
  ∑ i ∈ range (cutOrder n), (z-1)^i * jetCoeff n i

def logJet (n : ℕ) (z : ℂ) :=
  sourceLog n 1 + ∑ i ∈ range (cutOrder n), (z-1)^(i+1) / ((i:ℂ)+1) * jetCoeff n i

def logTail (n : ℕ) (z : ℂ) := sourceLog n z - logJet n z

def tailSlope (n : ℕ) (z : ℂ) := sourceSlope n z - slopeJet n z

def tailBound (n : ℕ) := 200 * (∫ x, (gapRatio x)^(beta n) ∂torus n)

variable {n i : ℕ} {z : ℂ}

theorem beta_ge (hn : 4 ≤ n) : 1+1/4 ≤ beta n := by
  unfold beta alpha
  linarith only [show (4:ℝ) ≤ n by exact_mod_cast hn]

theorem one_le_beta (hn : 4 ≤ n) : 1 ≤ beta n := by
  linarith only [beta_ge hn]

theorem beta_lt (n : ℕ) : beta n < alpha n := by
  exact sub_lt_self _ (by norm_num)

theorem cutOrder_le (hn : 4 ≤ n) : (cutOrder n:ℝ) ≤ beta n := by
  exact Nat.floor_le (zero_le_one.trans (one_le_beta hn))

theorem cutOrder_pos (hn : 4 ≤ n) : 0 < cutOrder n := by
  exact (Nat.one_le_floor_iff _).mpr (one_le_beta hn)

theorem jetCoeff_integrable (hn : 4 ≤ n) (hi : i ∈ range (cutOrder n)) :
    Integrable (fun x => (gapRatio x : ℂ)^(i+1)) (torus n) := by
  have hle : ((i+1:ℕ):ℝ) ≤ cutOrder n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  have h := gapRatio_integrable hn (show (1:ℝ) ≤ (i+1:ℕ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
    (hle.trans_lt ((cutOrder_le hn).trans_lt (beta_lt n)))
  simpa only [Real.rpow_natCast,← Complex.ofReal_pow] using! (h.ofReal (𝕜 := ℂ))

theorem gapRatio_ae (hn : 4 ≤ n) :
    ∀ᵐ x ∂torus n, gapRatio x = reciprocal x - 1 := by
  filter_upwards [scaled_lt_ae hn] with x hx
  have h := (sub_pos.mpr hx).ne'
  unfold gapRatio reciprocal
  field_simp
  ring

theorem jetCoeff_zero (hn : 4 ≤ n) : jetCoeff n 0 = (reciprocalMean n:ℂ) - 1 := by
  simp only [jetCoeff,zero_add,pow_one,integral_complex_ofReal]
  rw [integral_congr_ae (gapRatio_ae hn),integral_sub (reciprocal_integrable hn) (integrable_const _)]
  simp [reciprocalMean]

theorem logJet_one (n : ℕ) : logJet n 1 = sourceLog n 1 := by
  simp [logJet]

theorem logTail_one (n : ℕ) : logTail n 1 = 0 := by
  rw [logTail,logJet_one,sub_self]

theorem slopeJet_one (hn : 4 ≤ n) : slopeJet n 1 = (reciprocalMean n:ℂ) - 1 := by
  rw [slopeJet,Finset.sum_eq_single 0]
  · simp [jetCoeff_zero hn]
  · intro i _ hi; simp [hi]
  exact fun h => (h (mem_range.mpr (cutOrder_pos hn))).elim

theorem logJet_deriv (n : ℕ) (z : ℂ) : HasDerivAt (logJet n) (slopeJet n z) z := by
  unfold logJet slopeJet
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((((hasDerivAt_id' z).sub_const (1:ℂ)).pow (i+1)).div_const
    ((i:ℂ)+1)).mul_const (jetCoeff n i)
  have h₁ : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one,
    mul_div_cancel_left₀ _ h₁,Pi.pow_apply] using! h

theorem logJet_analytic (n : ℕ) (z : ℂ) : AnalyticAt ℂ (logJet n) z := by
  exact Differentiable.analyticAt (fun u => (logJet_deriv n u).differentiableAt) z

theorem logTail_continuous (hn : 4 ≤ n) : ContinuousOn (logTail n) cap := by
  exact (sourceLog_continuous hn).sub (fun z _ => (logJet_analytic n z).continuousAt.continuousWithinAt)

theorem logTail_deriv (hn : 4 ≤ n) (z : ℂ) (hz : z ∈ cap) (hne : z ≠ 1) :
    HasDerivAt (logTail n) (tailSlope n z) z := by
  exact (sourceLog_deriv hn z hz hne).sub (logJet_deriv n z)

theorem slopeTerm_integrable (hn : 4 ≤ n) (z : ℂ) (i : ℕ)
    (hi : i ∈ range (cutOrder n)) : Integrable (slopeTerm i z) (torus n) := by
  exact (jetCoeff_integrable hn hi).const_mul _

theorem tailBound_nn (n : ℕ) : 0 ≤ tailBound n := by
  exact mul_nonneg (by norm_num) (integral_nonneg fun x => Real.rpow_nonneg (gapRatio_nn x) _)

theorem tailSlope_bound (hn : 4 ≤ n) (hz : z ∈ cap) (hne : z ≠ 1) :
    ‖tailSlope n z‖ ≤ tailBound n * ‖z-1‖^(beta n - 1) := by
  have h : slopeJet n z = (∫ x, ∑ i ∈ range (cutOrder n), slopeTerm i z x ∂torus n) := by
    rw [integral_finsetSum _ (slopeTerm_integrable hn z)]
    simp only [slopeTerm,slopeJet,jetCoeff,integral_const_mul]
  have hi := gapRatio_integrable hn (one_le_beta hn) (beta_lt n)
  rw [tailSlope,sourceSlope,h,← integral_sub (int_torus (sourceDensity_continuous hn hz hne))
    (integrable_finsetSum _ (slopeTerm_integrable hn z))]
  apply le_trans (norm_integral_le_of_norm_le
    (hi.const_mul (200 * ‖z-1‖^(beta n - 1))) ?_)
  · rw [integral_const_mul,tailBound]; exact le_of_eq (by ring)
  exact (scaled_lt_ae hn).mono fun x hx => sourceDensity_bound hn hz hx (one_le_beta hn)
    (cutOrder_le hn) (Nat.lt_floor_add_one _)

theorem logTail_bound (hn : 4 ≤ n) (hz : z ∈ cap) :
    ‖logTail n z‖ ≤ tailBound n * ‖z-1‖^beta n := by
  have h : ‖logTail n z - logTail n 1‖ ≤ tailBound n * ‖z-1‖^(beta n-1) * ‖z-1‖ := by
    apply cap_mean_value hz (logTail_continuous hn) (logTail_deriv hn)
    intro u hu hne h
    exact (tailSlope_bound hn hu hne).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (norm_nonneg _) h (sub_nonneg.mpr (one_le_beta hn))) (tailBound_nn n))
  simpa only [logTail_one,sub_zero,mul_assoc,← Real.rpow_add_one' (norm_nonneg _)
    (show beta n-1+1 ≠ 0 by linarith only [one_le_beta hn]),sub_add_cancel] using h

end MirrorPeriods.Sunset
