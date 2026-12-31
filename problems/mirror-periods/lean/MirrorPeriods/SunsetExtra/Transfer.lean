module

public import MirrorPeriods.SunsetExtra.CauchyDecay

/-!
# Transfer for a little-o remainder on an enlarged disk
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Metric Asymptotics
variable {c p : ℝ} {f P : ℂ → ℂ} {m k : ℕ}

private theorem factorial_bound (m k : ℕ) :
    ((m:ℝ)+1)^k * (m.factorial:ℝ) ≤ ((m+k).factorial:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,Nat.factorial_succ]
    push_cast
    exact mul_le_mul (by linarith only [Nat.cast_nonneg (α := ℝ) k]) ih (by positivity) (by positivity)

private theorem coeff_shift (m k : ℕ) (f : ℂ → ℂ) :
    ‖taylorCoeff f (m+k)‖ * ((m:ℝ)+1)^k ≤ ‖taylorCoeff (iteratedDeriv k f) m‖ := by
  rw [taylorCoeff_formula,taylorCoeff_formula,iteratedDeriv_eq_iterate,Function.iterate_add_apply,
    iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,norm_div,norm_div,
    Complex.norm_natCast,Complex.norm_natCast]
  field_simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (factorial_bound m k) (norm_nonneg _)

private theorem coeff_shift_bound (hp : 0 ≤ p) {δ : ℝ}
    (h : ‖taylorCoeff (iteratedDeriv k f) m‖ ≤ δ * (m+(1:ℝ))^(k-p-2+1)) :
    (((m+k:ℕ):ℝ)^(p+1)) * ‖taylorCoeff f (m+k)‖ ≤ ((k:ℝ)+1)^(p+1) * δ := by
  have h₁ : (((m+k:ℕ):ℝ)^(p+1)) ≤ (k+(1:ℝ))^(p+1) * (m+(1:ℝ))^(p+1) := by
    rw [← mul_rpow (by positivity) (by positivity)]
    apply rpow_le_rpow (by positivity) _ (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  apply (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₂ := (coeff_shift m k f).trans h
  rw [show (k:ℝ)-p-2+1 = k-(p+1) by ring,Real.rpow_sub (by positivity),Real.rpow_natCast] at h₂
  field_simp at h₂
  simpa only [mul_comm] using h₂

/-- A direct version of singularity analysis. The comparison germ only
has to be analytic in a neighborhood of one. -/
theorem transfer_remainder (hc : 0 < c) (hc' : c ≤ 1) (hp : 0 ≤ p)
    (hf : AnalyticOnNhd ℂ f (wedge c)) (hP : AnalyticAt ℂ P 1)
    (hs : (f-P) =o[𝓝[wedge c] (1:ℂ)] (fun z => ‖z-1‖^p)) :
    CoeffLimit f (p+1) 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (p+2)
  have hq : 0 < (k:ℝ)-p-2 := by linarith
  have ha : AnalyticOnNhd ℂ (iteratedDeriv k f) closedExceptOne :=
    fun z hz => analytic_iterated (hf z (closedExceptOne_subset hc hz)) k
  have hd : Decays (iteratedDeriv k f) ((k:ℝ)-p-2+2) := by
    rw [sub_add_cancel]
    exact derivative_decay hc hc' hp hf hP hs (by linarith)
  unfold CoeffLimit
  apply (tendsto_add_atTop_iff_nat k).mp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 2 / ((k:ℝ)+1)^(p+1) := by positivity
  filter_upwards [cauchy_decay hq ha hd hδ] with m hm
  rw [dist_zero_right,norm_mul,Complex.norm_of_nonneg (by positivity)]
  apply (coeff_shift_bound hp hm).trans_lt
  rw [mul_div_cancel₀ _ (by positivity)]
  exact half_lt_self hε

end MirrorPeriods.Sunset
