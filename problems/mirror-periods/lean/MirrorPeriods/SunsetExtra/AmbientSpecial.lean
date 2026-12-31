module

public import MirrorPeriods.SunsetExtra.AmbientPositive

/-!
# Top coefficients and asymptotics of the decaying moments at the origin
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped Real


variable {n i j : ℕ} {z : ℂ}

/-- The top coefficient h^n, although not required for the descendants,
is included in the holomorphic ambient series. -/
theorem ambientExt_full_analytic (hn : 0 < n) (hj : j ≤ n) :
    AnalyticOnNhd ℂ (ambientExt n j) sourceDomain := by
  intro z hz
  obtain ⟨a,ha,hz'⟩ := damping_exists hz
  refine (ambientChart_analytic hn ha j z hz').congr ?_
  filter_upwards [(ambientDomain_open a).mem_nhds hz'] with w hw
  exact (ambientExt_chart hn hj ha hw).symm

theorem ambientExt_full_sum (hn : 0 < n) (hj : j ≤ n) (hz : ‖z‖ < 1) :
    HasSum (fun m => (ambientCoeff n m j:ℂ) * z^m) (ambientExt n j z) := by
  have h : z ∈ smallDomain 1 := by simpa [smallDomain]
  rw [ambientExt_chart hn hj Complex.one_re (smallDomain_subset _ h)]
  exact ambientChart_sum hn Complex.one_re hj h

theorem ambientExt_base (hn : 0 < n) : ambientExt n 0 0 = 1 := by
  refine (ambientExt_full_sum hn (Nat.zero_le n) (by simp : ‖(0:ℂ)‖ < 1)).unique ?_
  refine (hasSum_ite_eq 0 (1:ℂ)).congr_fun fun k => ?_
  by_cases hk : k = 0
  · rw [hk, ambientCoeff_base (Nat.zero_le n)]
    simp
  simp [hk]

def kPoint (t : ℝ) : ℂ := Real.exp (-t)

def kHalf (t : ℝ) : ℂ := t / 2

theorem kPoint_limit : Tendsto kPoint atTop (𝓝 0) := by
  simpa [kPoint] using! (Complex.continuous_ofReal.tendsto 0).comp
    Real.tendsto_exp_neg_atTop_nhds_zero

theorem kHalf_inv_limit : Tendsto (fun t => (kHalf t)⁻¹) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa [kHalf] using! h.const_mul (2:ℂ)

theorem kLimit_lower {f : ℝ → ℂ} (hi : i < j) {c : ℂ}
    (hf : Tendsto (fun t => f t / kHalf t ^ i) atTop (𝓝 c)) :
    Tendsto (fun t => f t / kHalf t ^ j) atTop (𝓝 0) := by
  have ht := hf.mul (kHalf_inv_limit.pow (j-i))
  rw [zero_pow (Nat.sub_ne_zero_of_lt hi), mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  rw [inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_of_le hi.le]

theorem kPoint_log (t : ℝ) : Complex.log (kPoint t) = -↑t := by
  rw [kPoint, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_neg]

theorem kLogPower_limit (i : ℕ) :
    Tendsto (fun t => jetPow (Complex.log (kPoint t)) i / kHalf t ^ i)
      atTop (𝓝 (besselFactor i:ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [jetPow, kPoint_log, kHalf, besselFactor]
  push_cast
  rw [div_right_comm, ← div_pow]
  congr 2
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

theorem ambientExt_point (hn : 0 < n) (hj : j ≤ n) :
    Tendsto (fun t => ambientExt n j (kPoint t)) atTop (𝓝 (ambientExt n j 0)) :=
  (ambientExt_full_analytic hn hj 0 sourceDomain_zero).continuousAt.tendsto.comp kPoint_limit

theorem ambientTwist_point (hn : 0 < n) (hj : j ≤ n) :
    Tendsto (fun t => ambientTwist n j (kPoint t) / kHalf t ^ j)
      atTop (𝓝 (besselFactor j:ℂ)) := by
  let f (i : ℕ) (t : ℝ) :=
    jetPow (Complex.log (kPoint t)) i * ambientExt n (j-i) (kPoint t)
  have ht (i : ℕ) : Tendsto (fun t => f i t / kHalf t ^ i) atTop
      (𝓝 ((besselFactor i:ℂ) * ambientExt n (j-i) 0)) := by
    have h := (kLogPower_limit i).mul (ambientExt_point hn ((Nat.sub_le j i).trans hj))
    simpa only [f, div_mul_eq_mul_div] using h
  have hl := tendsto_finsetSum (range j) fun i hi =>
    kLimit_lower (f := f i) (mem_range.mp hi) (ht i)
  have h := hl.add (ht j)
  rw [sum_const_zero, zero_add, Nat.sub_self, ambientExt_base hn, mul_one] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [ambientTwist, sum_range_succ, add_div, sum_div, f]

theorem kPoint_spread {t : ℝ} (ht : 0 < t) : spread (kPoint t) < 1 := by
  have h : kPoint t ∈ smallDomain 1 := by
    simp [kPoint, smallDomain, Complex.norm_exp, ht]
  simpa [ambientDomain] using smallDomain_subset _ h

theorem besselFactor_ne (j : ℕ) : (besselFactor j:ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- Triangular inversion of the connection formula gives the full leading
asymptotic of each decaying moment without a second limiting integral. -/
theorem kTerm_point (hn : 0 < n) (hj : j ≤ n) :
    Tendsto (fun t => kTerm n j (kPoint t) / kHalf t ^ j) atTop (𝓝 1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
  let g (i : ℕ) (t : ℝ) :=
    (besselFactor i:ℂ) * kTerm n i (kPoint t) * (ambientLead n (j-i):ℂ)
  have hs (i : ℕ) (hi : i ∈ range j) :
      Tendsto (fun t => g i t / kHalf t ^ j) atTop (𝓝 0) := by
    have h := mem_range.mp hi
    have h₀ := kLimit_lower (f := fun t => kTerm n i (kPoint t)) h
      (ih i h (h.le.trans hj))
    have h₁ := (h₀.const_mul (besselFactor i:ℂ)).mul_const (ambientLead n (j-i):ℂ)
    simpa only [g, mul_zero, zero_mul, ← mul_div_assoc, div_mul_eq_mul_div] using h₁
  have hl := ((ambientTwist_point hn hj).sub (tendsto_finsetSum (range j) hs)).div_const
    (besselFactor j:ℂ)
  rw [sum_const_zero, sub_zero, div_self (besselFactor_ne j)] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hp : 0 < (kPoint t).re := Real.exp_pos _
  rw [ambientTwist_expansion hn hj hp (kPoint_spread ht), sum_range_succ, add_div, sum_div]
  simp only [g, Nat.sub_self, ambientLead_zero, Complex.ofReal_one, mul_one, add_sub_cancel_left]
  rw [div_right_comm, mul_div_cancel_left₀ _ (besselFactor_ne j)]

theorem kTerm_asymptotic (hn : 0 < n) (hj : j ≤ n) :
    Asymptotics.IsEquivalent atTop
      (fun t : ℝ => kTerm n j (Real.exp (-t)))
      (fun t : ℝ => ((t:ℂ)/2)^j) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr (kTerm_point hn hj)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact pow_ne_zero _ (div_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') two_ne_zero)

end MirrorPeriods.Sunset