module

public import MirrorPeriods.SunsetExtra.AsymptoticSeries

/-!
# Expansion of the normalized radius to every order
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset Asymptotics

/-- Normalization used in the dimension expansion. -/
def normalizedRadius (n : ℕ) : ℝ := (n:ℝ) * ((n:ℝ)-1) * rho n

variable {k : ℕ}

theorem normalizedRadius_eq {n : ℕ} (hn : 0 < n) :
    normalizedRadius n = (1 - invDim n) * Real.exp (endpointLog n) := by
  have hn : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hp : 0 < mass n * rho n := mul_pos (sq_pos_of_ne_zero hn) (rho_pos n)
  rw [endpointLog,Real.exp_log hp,normalizedRadius,invDim,mass]
  field_simp

theorem endpointLog_approx (k : ℕ) :
    (fun n => endpointLog n - logTrunc k (invDim n)) =O[atTop]
      fun n => invDim n ^ (k+1) := by
  apply IsBigO.of_bound (remainderBound k)
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_of_nonneg (pow_nonneg (invDim_nonneg n) _),Real.norm_eq_abs]
  exact endpointLog_remainder hn k

theorem normalizedRadius_approx {F : ℝ → ℝ} (hk : 0 < k) (h0 : F 0 = 0)
    (hc : ContinuousAt F 0)
    (h : (fun n => endpointLog n - F (invDim n)) =O[atTop] fun n => invDim n ^ k) :
    (fun n => normalizedRadius n - (1 - invDim n) * Real.exp (F (invDim n))) =O[atTop]
      fun n => invDim n ^ k := by
  have ht : Tendsto (fun n => F (invDim n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,h0] using hc.tendsto.comp invDim_tendsto
  have ht' := (tendsto_const_nhds (x := (1:ℝ))).sub invDim_tendsto
  refine (mul_bounded ht' (exp_remainder hk ht h)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [normalizedRadius_eq hn,mul_sub]

theorem logTrunc_analytic (k : ℕ) : AnalyticAt ℝ (logTrunc k) 0 := by
  have h := walkPolynomial_analytic
  unfold logTrunc
  fun_prop

theorem normalizedRadius_all_orders :
    ∃ c, ∀ k, Matches normalizedRadius k c := by
  apply matches_all
  intro k
  have h := logTrunc_analytic k
  have hz : logTrunc k 0 = 0 := by simp [logTrunc]
  have ha : AnalyticAt ℝ (fun x => (1-x) * Real.exp (logTrunc k x)) 0 := by fun_prop
  have he := normalizedRadius_approx (Nat.succ_pos _) hz h.continuousAt (endpointLog_approx k)
  obtain ⟨c,hc⟩ := matches_of_analytic ha he
  exact ⟨c,hc.drop⟩

private def logFour (x : ℝ) := x + x^2 + 3/2*x^3 + 3*x^4

private theorem logFour_eq (x : ℝ) :
    logTrunc 4 x = logFour x + (-50/3 + 41/2*x - 33/4*x^2) * x^5 := by
  norm_num [logTrunc,sum_range_succ,walkPolynomial_one,walkPolynomial_two,
    walkPolynomial_three,walkPolynomial_four,logFour]
  ring

private theorem polynomial_tail {F : ℝ → ℝ} (hc : ContinuousAt F 0) (k : ℕ) :
    (fun n => F (invDim n) * invDim n ^ k) =O[atTop] fun n => invDim n ^ k :=
  mul_bounded (hc.tendsto.comp invDim_tendsto) (isBigO_refl _ _)

private theorem logFour_approx :
    (fun n => endpointLog n - logFour (invDim n)) =O[atTop] fun n => invDim n ^ 5 := by
  apply (endpointLog_approx 4).triangle
  apply (polynomial_tail (F := fun x => -50/3 + 41/2*x - 33/4*x^2) (by fun_prop) 5).congr_left
  intro n
  rw [logFour_eq,add_sub_cancel_left]

private theorem logFour_bound :
    (fun n => logFour (invDim n)) =O[atTop] invDim := by
  have h := polynomial_tail (F := fun x => 1 + x + 3/2*x^2 + 3*x^3) (by fun_prop) 1
  simp only [pow_one] at h
  apply h.congr_left
  intro n
  unfold logFour
  ring

private def expFour (x : ℝ) := (1 - x) * ∑ i ∈ range 5, logFour x ^ i / i.factorial

private theorem expFour_approx :
    (fun n => normalizedRadius n - expFour (invDim n)) =O[atTop] fun n => invDim n ^ 5 := by
  have h := normalizedRadius_approx (by decide : 0 < 5) (F := logFour) (by norm_num [logFour])
    (by unfold logFour; fun_prop) logFour_approx
  apply h.triangle
  have ht := logFour_bound.trans_tendsto invDim_tendsto
  have hu := ((Real.exp_sub_sum_range_isBigO_pow 5).comp_tendsto ht).trans (logFour_bound.pow 5)
  apply (mul_bounded ((tendsto_const_nhds (x := (1:ℝ))).sub invDim_tendsto) hu).congr_left
  intro n
  simp only [Function.comp_def,expFour,mul_sub]

private def radiusFour (x : ℝ) := 1 + 1/2*x^2 + 7/6*x^3 + 23/8*x^4

private def highTerms (x : ℝ) :=
  3/8 + 15/8*x + 3*x^2 + 59/16*x^3 + 5/24*x^4 + 25/16*x^5 + 19/16*x^6 -
  45/128*x^7 - 531/128*x^8 - 27/8*x^9 - 45/16*x^10 - 27/8*x^11 - 27/8*x^12

private theorem expFour_eq (x : ℝ) : expFour x = radiusFour x + highTerms x * x^5 := by
  norm_num [expFour,sum_range_succ,Nat.factorial,logFour,radiusFour,highTerms]
  ring

/-- First four correction orders, with a fifth-order error. -/
theorem normalizedRadius_four :
    (fun n => normalizedRadius n -
      (1 + 1/2*invDim n ^ 2 + 7/6*invDim n ^ 3 + 23/8*invDim n ^ 4))
      =O[atTop] fun n => invDim n ^ 5 := by
  apply expFour_approx.triangle
  apply (polynomial_tail (F := highTerms) (by unfold highTerms; fun_prop) 5).congr_left
  intro n
  rw [expFour_eq, radiusFour,add_sub_cancel_left]

/-- A single sequence of constants, with the first five values, valid at
every order of the asymptotic expansion in inverse dimension. -/
theorem dimension_expansion :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 1/2 ∧ c 3 = 7/6 ∧ c 4 = 23/8 ∧
      ∀ k : ℕ, (fun n : ℕ => (n:ℝ) * ((n:ℝ)-1) * rho n -
        ∑ m ∈ range k, ((n:ℝ)⁻¹)^m * c m) =O[atTop] fun n => ((n:ℝ)⁻¹)^k := by
  obtain ⟨c,hc⟩ := normalizedRadius_all_orders
  let d : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 2 then 1/2 else
    if j = 3 then 7/6 else if j = 4 then 23/8 else 0
  have hd : Matches normalizedRadius 5 d := by
    apply normalizedRadius_four.congr_left
    intro n
    norm_num [d,sum_range_succ]
    ring
  have h := (hc 5).unique hd
  refine ⟨c,?_,?_,?_,?_,?_,hc⟩
  all_goals rw [h _ (by decide)]; norm_num [d]

end MirrorPeriods.Sunset
