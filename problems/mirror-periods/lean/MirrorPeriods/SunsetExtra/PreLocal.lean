module

public import MirrorPeriods.SunsetExtra.SlitPrimitive

/-!
# The local hypergeometric series before exponential normalization
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset

def preLocal (A : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | j+1 => slitPrimitive (dslope (A j - preLocal A j) 0)

variable {n j m : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ} {z : ℂ}

theorem preLocal_at_zero (A : ℕ → ℂ → ℂ) (j : ℕ) :
    preLocal A j 0 = if j = 0 then 1 else 0 := by
  cases j <;> simp [preLocal,slitPrimitive_zero]

theorem AmbientLaw.preLocal_analytic (h : AmbientLaw n B A L) (hj : j ≤ n) :
    AnalyticOnNhd ℂ (preLocal A j) sourceDomain := by
  induction j with
  | zero => exact fun _ _ => analyticAt_const
  | succ j ih =>
    apply slitPrimitive_analytic
    rw [Complex.differentiableOn_dslope (sourceDomain_open.mem_nhds sourceDomain_zero)]
    exact (h.analytic j hj).differentiableOn.sub (ih (by omega)).differentiableOn

theorem AmbientLaw.preLocal_deriv (h : AmbientLaw n B A L) (hj : j < n)
    (hz : z ∈ sourceDomain) :
    HasDerivAt (preLocal A (j+1)) (dslope (A j - preLocal A j) 0 z) z := by
  apply slitPrimitive_deriv _ hz
  rw [Complex.differentiableOn_dslope (sourceDomain_open.mem_nhds sourceDomain_zero)]
  exact (h.analytic j hj).differentiableOn.sub (h.preLocal_analytic hj.le).differentiableOn

theorem AmbientLaw.preLocal_euler (h : AmbientLaw n B A L) (hj : j < n)
    (hz : z ∈ sourceDomain) :
    z * deriv (preLocal A (j+1)) z = A j z - preLocal A j z := by
  have he : A j 0 - preLocal A j 0 = 0 := by rw [h.at_zero hj,preLocal_at_zero,sub_self]
  by_cases hh : z = 0
  · simp [hh,he]
  rw [(h.preLocal_deriv hj hz).deriv,dslope_of_ne _ hh,slope_def_field,Pi.sub_apply,Pi.sub_apply,
    he,sub_zero,sub_zero,mul_div_cancel₀ _ hh]

theorem taylorCoeff_euler {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    taylorCoeff (fun z => z * deriv f z) (m+1) =
      ((m:ℂ)+1) * taylorCoeff f (m+1) := by
  change taylorCoeff ((id : ℂ → ℂ) * deriv f) (m+1) = ((m:ℂ)+1) * taylorCoeff f (m+1)
  rw [taylorCoeff_formula,taylorCoeff_formula,iteratedDeriv_mul contDiffAt_id hf.deriv.contDiffAt,
    Finset.sum_eq_single 1]
  · simp [iteratedDeriv_succ',mul_div_assoc]
  · intro i _ hi; simp [iteratedDeriv_id,hi]
  simp

theorem taylorCoeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (m : ℕ) : taylorCoeff (f-g) m = taylorCoeff f m - taylorCoeff g m := by
  rw [taylorCoeff_formula,taylorCoeff_formula,taylorCoeff_formula,
    iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div]

theorem taylorCoeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0:ℂ)] g)
    (m : ℕ) : taylorCoeff f m = taylorCoeff g m := by
  rw [taylorCoeff_formula,taylorCoeff_formula,h.iteratedDeriv_eq]

theorem AmbientLaw.preLocal_step (h : AmbientLaw n B A L) (hj : j < n) (m : ℕ) :
    taylorCoeff (preLocal A (j+1)) (m+1) =
      ((B (m+1) j:ℂ) - taylorCoeff (preLocal A j) (m+1)) / ((m:ℂ)+1) := by
  have h₁ : (fun z => z * deriv (preLocal A (j+1)) z) =ᶠ[𝓝 (0:ℂ)] A j - preLocal A j :=
    (sourceDomain_open.eventually_mem sourceDomain_zero).mono fun _ hz => h.preLocal_euler hj hz
  have he := taylorCoeff_congr h₁ (m+1)
  rw [taylorCoeff_euler (h.preLocal_analytic hj 0 sourceDomain_zero),
    taylorCoeff_sub (h.analytic j hj 0 sourceDomain_zero)
      (h.preLocal_analytic hj.le 0 sourceDomain_zero),h.taylor hj] at he
  exact (eq_div_iff_mul_eq (by exact_mod_cast Nat.succ_ne_zero m)).mpr (by rw [mul_comm]; exact he)

/-- Coefficient of h to the power j+1 in h B_m(h)/(m+h), for m positive. -/
def localCoeff (B : ℕ → ℕ → ℝ) (m j : ℕ) :=
  ∑ i ∈ range (j+1), (-1:ℝ)^i * B m (j-i) / (m:ℝ)^(i+1)

theorem localCoeff_step (B : ℕ → ℕ → ℝ) (m j : ℕ) :
    localCoeff B m (j+1) = (B m (j+1) - localCoeff B m j) / m := by
  rw [localCoeff,Finset.sum_range_succ',localCoeff,sub_div,Finset.sum_div]
  simp only [Nat.add_sub_add_right,pow_zero,zero_add,one_mul,tsub_zero,pow_one]
  rw [sub_eq_add_neg,add_comm,← Finset.sum_neg_distrib]
  apply congrArg (B m (j+1) / (m:ℝ) + ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ (-1:ℝ),pow_succ (m:ℝ) (i+1),← div_div]
  ring

theorem AmbientLaw.preLocal_coeff (h : AmbientLaw n B A L) (hj : j < n) (m : ℕ) :
    taylorCoeff (preLocal A (j+1)) (m+1) = (localCoeff B (m+1) j : ℂ) := by
  induction j with
  | zero =>
    rw [h.preLocal_step hj]
    simp [preLocal,taylorCoeff_formula,iteratedDeriv_const,localCoeff]
  | succ j ih =>
    rw [h.preLocal_step hj,localCoeff_step,ih (by omega)]
    push_cast
    rfl

theorem taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff_formula]

theorem taylorCoeff_hasSum {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (hz : ‖z‖ < r) :
    HasSum (fun i => taylorCoeff f i * z^i) (f z) := by
  have ht := taylorSeries_expansion ((norm_nonneg _).trans_lt hz) hf
  have h := ht.hasSum_sub (show z ∈ Metric.eball _ _ by
    rw [Metric.eball_ofReal,Metric.mem_ball,dist_zero_right]; exact hz)
  simpa only [sub_zero,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,
    taylorCoeff,mul_comm] using h

theorem AmbientLaw.preLocal_series (h : AmbientLaw n B A L) (hj : j < n) (hz : ‖z‖ < 1) :
    HasSum (fun m => (localCoeff B (m+1) j:ℂ) * z^(m+1)) (preLocal A (j+1) z) := by
  have ha := (h.preLocal_analytic hj).mono ball_sourceDomain
  have ht := (hasSum_nat_add_iff' 1).mpr (taylorCoeff_hasSum ha hz)
  simpa [h.preLocal_coeff hj,taylorCoeff_zero,preLocal_at_zero] using ht

theorem sourceB_taylor (hn : 4 ≤ n) (m : ℕ) :
    taylorCoeff (sourceB n) m = (moment n m:ℂ) := by
  have he : sourceB n = geometricAverage (fun _ : Angles n => 1) scaled := by
    funext z
    simp [sourceB,geometricAverage,Stieltjes,normalized_height hn]
  have hp := geometricMean_expansion (continuous_const (y := (1:ℝ)))
    (continuous_scaled (n := n)) scaled_nn scaled_le
  have h₀ : HasFPowerSeriesAt (sourceB n) (taylorSeries (sourceB n)) 0 := by
    rw [he]
    exact hp.analyticAt.hasFPowerSeriesAt
  rw [← he] at hp
  simp [taylorCoeff,h₀.eq_formalMultilinearSeries hp,geometricMeanSeries,moment]

theorem AmbientLaw.moment (h : AmbientLaw n B A L) (hn : 4 ≤ n) (m : ℕ) :
    B m 0 = moment n m := by
  apply Complex.ofReal_injective
  rw [← h.taylor (by omega : 0<n),← sourceB_taylor hn]
  apply taylorCoeff_congr
  exact (sourceDomain_open.eventually_mem sourceDomain_zero).mono fun z hz => h.primary z hz

theorem AmbientLaw.preLocal_one (h : AmbientLaw n B A L) (hn : 4 ≤ n) (hz : ‖z‖ < 1) :
    preLocal A 1 z = sourceLog n z := by
  have ht := (hasSum_nat_add_iff' 1).mpr
    (torusLog_hasSum (continuous_scaled (n := n)) scaled_nn scaled_le hz)
  have hs := h.preLocal_series (by omega : 0<n) hz
  rw [sourceLog_torus hn]
  apply hs.unique
  simpa [localCoeff,h.moment hn,Sunset.moment,torusPower,mul_comm] using! ht

end MirrorPeriods.Sunset
