module

public import MirrorPeriods.SunsetExtra.AmbientGammaSeries
public import MirrorPeriods.SunsetExtra.LocalTransfer

/-!
# Explicit Bessel formula for the diagonal descendant coefficients
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


variable {n j : ℕ}

theorem ambientRegular_full (hn : 4 ≤ n) (hj : j ≤ n) :
    ambientRegular n j =ᶠ[𝓝[sourceDomain] (1:ℂ)]
      ambientRemainder n (ambientExt n) (ambientLead n) j := by
  have hp : 0 < n := by omega
  refine ambient_continue ?_ ?_ ?_
  · exact ambientRegular_analytic hp j
  · intro w hw hs
    have h : AnalyticAt ℂ (ambientTwist n j) w :=
      analyticAt_fun_sum _ fun i _ =>
        (ambient_jetPow_log hw i).mul (ambientExt_full_analytic hp
          ((Nat.sub_le j i).trans hj) w hs)
    exact h.sub (analyticAt_const.mul (ambient_sourceB_analytic hn w hs))
  intro w hw hs
  have h : w ∈ ambientDomain 1 := by simpa [ambientDomain]
  change ambientRegular n j w = ambientTwist n j w - (ambientLead n j:ℂ) * sourceB n w
  rw [ambientRegular_eq hp hj hw hs, ambientExt_zero hn (ambientDomain_slit Complex.one_re h)]

theorem ambient_value (hn : 4 ≤ n) (hj : j ≤ n) :
    ambientValue n (ambientExt n) (ambientLead n) j = ambientRegular n j 1 := by
  have := wedge_cluster (show (0:ℝ) < 99/100 by norm_num)
  have ht := (ambientRegular_analytic (by omega : 0 < n) j).continuousAt.tendsto
  exact ((ht.mono_left nhdsWithin_le_nhds).congr'
    ((ambientRegular_full hn hj).filter_mono (nhdsWithin_mono _ wedge_sourceDomain))).limUnder_eq

theorem ambient_descConstant (hn : 4 ≤ n) (hj : j ≤ n) :
    descConstant n (ambientExt n) (ambientLead n) j =
      -twist (-sourceLog n 1) (fun i => ambientRegular n i 1) j := by
  rw [descConstant, twist, twist]
  congr 1
  exact sum_congr rfl fun i _ => congrArg _ (ambient_value hn ((Nat.sub_le j i).trans hj))

theorem ambient_descConstant_one (hn : 4 ≤ n) :
    descConstant n (ambientExt n) (ambientLead n) 1 = 2 * kTerm n 1 1 := by
  rw [(ambient_law hn).descConstant_one hn, ambient_value hn (by omega : 1 ≤ n),
    ambientRegular_one]
  ring

theorem ambient_descConstant_one_positive (hn : 4 ≤ n) :
    KPositive (descConstant n (ambientExt n) (ambientLead n) 1) := by
  rw [ambient_descConstant_one hn]
  exact KPositive.mul ⟨2, by norm_num, by norm_num⟩
    (kTerm_positive (by omega) (by norm_num))

theorem ambient_descConstant_one_pos (hn : 4 ≤ n) :
    0 < (descConstant n (ambientExt n) (ambientLead n) 1).re :=
  (ambient_descConstant_one_positive hn).re_pos

def kPositiveJet (n : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun i => if i = 0 then 0 else (besselFactor i:ℂ) * kTerm n i 1

theorem ambientRegular_coeff (n j : ℕ) :
    ambientRegular n j 1 = coeff j (kPositiveJet n * jetCast (ambientLeadJet n)) := by
  rw [ambientRegular, ps_coeff_mul, ← add_sum_erase _ _ (show 0 ∈ range (j+1) by simp)]
  simp only [kPositiveJet, coeff_mk, ite_true, zero_mul, zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_right (mem_erase.mp hi).1, jetCast_coeff, ambientLead]

theorem ambient_descConstant_coeff (hn : 4 ≤ n) (hj : j ≤ n) :
    descConstant n (ambientExt n) (ambientLead n) j =
      -coeff j (jetExp (-sourceLog n 1) * jetCast (ambientLeadJet n) * kPositiveJet n) := by
  rw [ambient_descConstant hn hj, twist, mul_assoc, mul_comm (jetCast _), ps_coeff_mul]
  simp only [jetExp_coeff, ambientRegular_coeff, eCoeff, jetPow]

end MirrorPeriods.Sunset