module

public import MirrorPeriods.SunsetExtra.MomentPolynomial
public import MirrorPeriods.SunsetExtra.Strict

/-!
# Dimension-dependent remainder estimates for the logarithmic radius
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset

variable {n : ℕ}

/-- The potential at the endpoint in normalized variables. -/
def endpointLog (n : ℕ) := Real.log (mass n * rho n)

/-- Coefficients of the series for the logarithmic radius, with shift by one. -/
def logTerm (n m : ℕ) := moment n (m+1) / ((m:ℝ)+1)

theorem endpointLog_eq (hn : 4 ≤ n) :
    endpointLog n = -(∫ x, Real.log (1 - scaled x) ∂torus n) := by
  rw [endpointLog,rho_eq hn,←mul_assoc,mul_inv_cancel₀ (mass_pos hn).ne',one_mul,Real.log_exp]

theorem logTerm_nn (n m : ℕ) : 0 ≤ logTerm n m :=
  div_nonneg (moment_nn n _) (by positivity)

theorem endpointLog_series (hn : 4 ≤ n) : HasSum (logTerm n) (endpointLog n) := by
  rw [endpointLog_eq hn,← integral_neg]
  have ht : Integrable (fun x => ∑' m : ℕ, scaled x ^ m) (torus n) := by
    apply (reciprocal_integrable hn).congr
    filter_upwards [scaled_lt_ae hn] with x hx
    exact (tsum_geometric_of_lt_one (scaled_nn x) hx).symm
  change HasSum (fun m => logTerm n m) _
  simp only [logTerm,moment,← integral_div]
  refine hasSum_integral_of_dominated_convergence (fun m x => scaled x ^ m)
    (fun _ => (int_torus (by fun_prop)).aestronglyMeasurable) ?_ ?_ ht ?_
  · intro m
    refine Eventually.of_forall fun x => ?_
    have h := scaled_nn x
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by simp)).trans
      (pow_le_pow_of_le_one h (scaled_le x) (by omega))
  · filter_upwards [scaled_lt_ae hn] with x hx
    exact summable_geometric_of_lt_one (scaled_nn x) hx
  filter_upwards [scaled_lt_ae hn] with x hx
  exact Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg (scaled_nn x)])

theorem moment_antitone (n : ℕ) : Antitone (moment n) := by
  intro i j hij
  exact integral_mono (int_torus (continuous_scaled.pow j)) (int_torus (continuous_scaled.pow i))
    (fun x => pow_le_pow_of_le_one (scaled_nn x) (scaled_le x) hij)

theorem logTerm_le {k m : ℕ} (h : k ≤ m+1) (n : ℕ) :
    logTerm n m ≤ (k.factorial : ℝ) * ((n:ℝ)⁻¹)^k := by
  rw [logTerm,inv_pow,← div_eq_mul_inv]
  exact (div_le_self (moment_nn _ _) (by simp)).trans
    (((moment_antitone n h)).trans (moment_factorial _ _))

private theorem logTerm_majorant (n k m : ℕ) (h : 2*k ≤ m+1) :
    logTerm n m ≤ ((n:ℝ)⁻¹)^k * (moment n (m+1) +
      ((2*k).factorial : ℝ) * (((m:ℝ)+1)⁻¹)^2) := by
  let t := ((n:ℝ)⁻¹)^k
  have ht : 0 ≤ t := by unfold t; positivity
  have hm := moment_nn n (m+1)
  rw [logTerm,div_eq_mul_inv,mul_add]
  rcases le_total ((m:ℝ)+1)⁻¹ t with hle|hle
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hle hm
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have h₂ := (moment_antitone n h).trans (moment_factorial n (2*k))
  rw [div_eq_mul_inv,← inv_pow,show 2*k = k+k by omega,pow_add] at h₂
  apply (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ((m:ℝ)+1)⁻¹ by positivity)).trans
  convert mul_le_mul_of_nonneg_left hle
    (show 0 ≤ t * ((2*k).factorial:ℝ) * ((m:ℝ)+1)⁻¹ by positivity) using 1
  all_goals simp only [t,two_mul]; ring

private theorem square_sum_le (N : ℕ) :
    ∑ i ∈ range N, (((i:ℝ)+1)⁻¹)^2 ≤ 2 := by
  have h : ∀ i : ℕ, (((i:ℝ)+1)⁻¹)^2 ≤ 2 / (i+1:ℝ) - 2 / ((i+1:ℕ)+1:ℝ) := by
    intro i
    push_cast
    field_simp
    linarith [(Nat.cast_nonneg (α := ℝ) i)]
  apply (sum_le_sum (s := range N) (fun i _ => h i)).trans
  rw [sum_range_sub' (fun i => 2 / (i+1:ℝ))]
  simpa using sub_le_self (2:ℝ) (show 0 ≤ 2 / ((N:ℝ)+1) by positivity)

private theorem far_tail_le (hn : 4 ≤ n) (k : ℕ) :
    ∑' i, logTerm n (i+2*k) ≤
      ((n:ℝ)⁻¹)^k * (128845/65536 + ((2*k).factorial:ℝ)*2) := by
  apply Real.tsum_le_of_sum_range_le (fun _ => logTerm_nn _ _)
  intro N
  have h : ∀ i : ℕ, logTerm n (i+2*k) ≤ ((n:ℝ)⁻¹)^k *
      (moment n i + ((2*k).factorial:ℝ) * (((i:ℝ)+1)⁻¹)^2) := by
    intro i
    apply (logTerm_majorant n k _ (by omega)).trans
    have hm : moment n (i+2*k+1) ≤ moment n i := moment_antitone n (by omega)
    gcongr
    omega
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (moment_partial hn N)
    (mul_le_mul_of_nonneg_left (square_sum_le N) (by positivity))) (by positivity)

def logTrunc (k : ℕ) (t : ℝ) :=
  ∑ m ∈ range k, t^(m+1) * walkPolynomial (m+1) t / ((m:ℝ)+1)

def remainderBound (k : ℕ) :=
  ((k:ℝ)+2) * ((k+1).factorial:ℝ) + (128845/65536 + ((2*(k+1)).factorial:ℝ)*2)

theorem endpointLog_remainder (hn : 4 ≤ n) (k : ℕ) :
    |endpointLog n - logTrunc k (n:ℝ)⁻¹| ≤ remainderBound k * ((n:ℝ)⁻¹)^(k+1) := by
  have hsum := endpointLog_series hn
  have hp : logTrunc k (n:ℝ)⁻¹ = ∑ i ∈ range k, logTerm n i := by
    simp only [logTrunc,logTerm,moment_polynomial (by omega : 0 < n)]
  rw [hp,← hsum.tsum_eq,← hsum.summable.sum_add_tsum_nat_add k,add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg (fun _ => logTerm_nn _ _))]
  have hs := (summable_nat_add_iff k).mpr hsum.summable
  rw [← hs.sum_add_tsum_nat_add (k+2),remainderBound,add_mul]
  apply add_le_add
  · have h := sum_le_sum (s := range (k+2))
      (fun i _ => logTerm_le (by omega : k+1 ≤ i+k+1) n)
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc] using h
  simp_rw [show ∀ i : ℕ, i + (k+2) + k = i + 2*(k+1) from fun _ => by omega]
  simpa only [mul_comm] using far_tail_le hn (k+1)

end MirrorPeriods.Sunset
