module

public import MirrorPeriods.SunsetExtra.AmbientSpecial

/-!
# The analytic Gamma function represented by the logarithmic moments
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


variable {h : ℂ} {x : ℝ}

theorem jetExp_series (a h : ℂ) :
    HasSum (fun k => coeff k (jetExp a) * h^k) (Complex.exp (a*h)) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun k => ?_
  rw [jetExp_coeff, jetPow, mul_pow, div_mul_eq_mul_div]

theorem lagTerm_series (h : ℂ) (hx : 0 < x) :
    HasSum (fun k => lagTerm 1 0 k x * h^k) ((Real.exp (-x):ℂ) * (x:ℂ)^h) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  refine ((jetExp_series _ h).mul_left _).congr_fun fun k => ?_
  simp [lagTerm, logAtom, damp, jetExp_coeff, mul_assoc]

theorem lagTerm_series_bound (h : ℂ) (k : ℕ) (hx : 0 < x) :
    ‖lagTerm 1 0 k x * h^k‖ ≤ (2*‖h‖)^k *
      (powerMass (1/2) 1 x + powerMass (-1/2) 1 x) := by
  rw [norm_mul, norm_pow, lagTerm_norm Complex.one_re _ _ hx,
    norm_one, one_pow, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  refine (mul_le_mul_of_nonneg_right
    (logMass_bound 0 k 1 hx) (pow_nonneg (norm_nonneg h) k)).trans_eq ?_
  simp only [logMajorant, Nat.cast_zero, zero_add, mul_pow]
  ring

theorem lagJet_series (hh : ‖h‖ < 1/2) :
    HasSum (fun k => coeff k (lagJet 1 0) * h^k) (Complex.Gamma (1+h)) := by
  have hp : 0 < (1+h).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith [Complex.abs_re_le_norm h, neg_le_abs h.re]
  let F (k : ℕ) (x : ℝ) := lagTerm 1 0 k x * h^k
  let G (x : ℝ) := powerMass (1/2) 1 x + powerMass (-1/2) 1 x
  have hi : Integrable G posAxis := (powerMass_int (by norm_num) zero_lt_one).add
    (powerMass_int (by norm_num) zero_lt_one)
  let b (k : ℕ) (x : ℝ) := (2*‖h‖)^k * G x
  have hs : Summable (fun k : ℕ => (2*‖h‖)^k) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hb : Integrable (fun x => ∑' k, b k x) posAxis := by
    simp only [b, tsum_mul_right]
    exact hi.const_mul _
  have ht := hasSum_integral_of_dominated_convergence (F := F)
    (f := fun x : ℝ => (Real.exp (-x):ℂ) * (x:ℂ)^h) b
    (fun _ => ((lagTerm_measurable 1 0 _).mul_const _).aestronglyMeasurable)
    (fun k => ae_posAxis.mono fun _ hx => lagTerm_series_bound h k hx)
    (ae_of_all _ fun _ => hs.mul_right _) hb
    (ae_posAxis.mono fun _ hx => lagTerm_series h hx)
  rw [Complex.Gamma_eq_integral hp, Complex.GammaIntegral, add_sub_cancel_left]
  simpa only [lagJet_coeff, F, integral_mul_const] using! ht

def jetTaylor (f : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk (taylorCoeff f)

theorem jetTaylor_coeff (f : ℂ → ℂ) (j : ℕ) : coeff j (jetTaylor f) = taylorCoeff f j :=
  coeff_mk _ _

variable {f g : ℂ → ℂ} {P : PowerSeries ℂ}

theorem jetTaylor_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTaylor (f*g) = jetTaylor f * jetTaylor g := by
  ext j
  simp only [ps_coeff_mul, jetTaylor_coeff, taylorCoeff_formula]
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℂ (mem_range_succ_iff.mp hi)]
  have h (k : ℕ) : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h]

theorem jetTaylor_congr (he : f =ᶠ[𝓝 0] g) : jetTaylor f = jetTaylor g := by
  ext i
  rw [jetTaylor_coeff, jetTaylor_coeff, taylorCoeff_formula, taylorCoeff_formula,
    he.iteratedDeriv_eq]

theorem jetTaylor_series
    (hs : ∀ᶠ h in 𝓝 (0:ℂ), HasSum (fun k => coeff k P * h^k) (f h)) :
    AnalyticAt ℂ f 0 ∧ jetTaylor f = P := by
  have hp : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ fun i => coeff i P) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hs] with h hh
    simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      using hh
  have he : taylorSeries f = FormalMultilinearSeries.ofScalars ℂ fun i => coeff i P :=
    hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  refine ⟨hp.analyticAt, ?_⟩
  ext i
  rw [jetTaylor_coeff, taylorCoeff, he, FormalMultilinearSeries.coeff_ofScalars]

def gammaShift (h : ℂ) := Complex.Gamma (1+h)

def leadNumerator (n : ℕ) (h : ℂ) := Complex.exp (ambientShift n * h)

def leadFunction (n : ℕ) (h : ℂ) := leadNumerator n h / (gammaShift h)^2

theorem gammaShift_spec : AnalyticAt ℂ gammaShift 0 ∧ jetTaylor gammaShift = lagJet 1 0 := by
  refine jetTaylor_series ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with h hh
  exact lagJet_series (by simpa using hh)

theorem leadNumerator_spec (n : ℕ) :
    AnalyticAt ℂ (leadNumerator n) 0 ∧ jetTaylor (leadNumerator n) = jetExp (ambientShift n) :=
  jetTaylor_series (Eventually.of_forall fun h => jetExp_series _ h)

theorem gammaShift_zero : gammaShift 0 = 1 := by simp [gammaShift]

theorem leadFunction_analytic (n : ℕ) : AnalyticAt ℂ (leadFunction n) 0 :=
  (leadNumerator_spec n).1.div (gammaShift_spec.1.pow 2)
    (by simp [gammaShift_zero])

theorem leadFunction_jet (n : ℕ) :
    jetTaylor (leadFunction n) = jetCast (ambientLeadJet n) := by
  have he : (gammaShift * gammaShift) * leadFunction n =ᶠ[𝓝 0] leadNumerator n := by
    filter_upwards [gammaShift_spec.1.continuousAt.eventually_ne
      (gammaShift_zero.trans_ne one_ne_zero)] with h hh
    rw [Pi.mul_apply, Pi.mul_apply, leadFunction, ← sq, mul_div_cancel₀ _ (pow_ne_zero 2 hh)]
  have hp := jetTaylor_congr he
  rw [jetTaylor_mul (gammaShift_spec.1.mul gammaShift_spec.1) (leadFunction_analytic n),
    jetTaylor_mul gammaShift_spec.1 gammaShift_spec.1, gammaShift_spec.2,
    ← sq, (leadNumerator_spec n).2] at hp
  rw [ambientLeadJet_cast, ← hp, ← mul_assoc, PowerSeries.inv_mul_cancel _ ?_, one_mul]
  simp [lagJet_const Complex.one_re]

theorem ambientLead_taylor (n j : ℕ) :
    (ambientLead n j:ℂ) = taylorCoeff (leadFunction n) j := by
  rw [← jetTaylor_coeff, leadFunction_jet, jetCast_coeff, ambientLead]

theorem leadFunction_formula {n : ℕ} (hn : 0 < n) (h : ℂ) :
    leadFunction n h = (n:ℂ)^(2*h) *
      Complex.exp (-2 * Real.eulerMascheroniConstant * h) / Complex.Gamma (1+h)^2 := by
  rw [leadFunction, gammaShift, leadNumerator, ambientShift,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'),
    ← Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  congr 2
  push_cast
  ring

end MirrorPeriods.Sunset