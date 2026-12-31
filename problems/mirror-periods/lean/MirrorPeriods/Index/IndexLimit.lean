module

public import MirrorPeriods.Index.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic exponent of the quotient order
-/

@[expose] public section
namespace MirrorPeriods.Index

open Filter Topology Real

theorem base_tends : Tendsto (fun n : ℕ => log (base n:ℝ)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp (f := fun n : ℕ => (base n:ℝ))
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro n
  have h : (n:ℤ) ≤ base n := by unfold base; have := syl_large n; omega
  exact_mod_cast h

theorem defect_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ (defect n:ℝ) := by
  have hp : 1 ≤ defect n := Int.gcd_pos_of_ne_zero_left _ (defect_bound n hn).1.ne'
  exact_mod_cast hp

theorem defect_log_limit :
    Tendsto (fun n : ℕ => log (defect n:ℝ) / log (base n:ℝ)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2, base_tends.eventually (eventually_gt_atTop 0)]
      with n hn hb
    exact ha.trans_le (div_nonneg (log_nonneg (defect_one hn)) hb.le)
  intro a ha
  obtain ⟨q,hq⟩ := exists_nat_gt (1/a)
  obtain ⟨N,hN⟩ := loss_subpower q
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop N,
    base_tends.eventually (eventually_gt_atTop 0)] with n hn hN' hb
  have hd : 0 < (defect n:ℝ) := lt_of_lt_of_le zero_lt_one (defect_one hn)
  have h := log_le_log (pow_pos hd q) (show (defect n:ℝ)^q ≤ (base n:ℝ) by
    exact_mod_cast hN n hN')
  rw [log_pow] at h
  rw [div_lt_iff₀ ha] at hq
  have hq' : (0:ℝ) < q := pos_of_mul_pos_left (zero_lt_one.trans hq) ha.le
  rw [div_lt_iff₀ hb]
  apply lt_of_mul_lt_mul_left _ hq'.le
  linarith only [h, mul_lt_mul_of_pos_right hq hb]

theorem log_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 * log (base n:ℝ) - log 81 ≤ log (mPrime n:ℝ) ∧
    log (mPrime n:ℝ) ≤ 2 * log (base n:ℝ) + log 21 := by
  obtain ⟨h₁,h₂⟩ := quadratic_sylvester n hn
  have hm : (0:ℝ) < mPrime n := by exact_mod_cast (defect_bound n hn).1
  have hb : (0:ℝ) < base n := by exact_mod_cast (show 0 < base n from base_one n)
  have hl := log_le_log (pow_pos hb 2)
    (show (base n:ℝ)^2 ≤ 81*(mPrime n:ℝ) by exact_mod_cast h₁)
  have hu := log_le_log hm
    (show (mPrime n:ℝ) ≤ 21*(base n:ℝ)^2 by exact_mod_cast h₂)
  rw [log_pow, log_mul (by norm_num) hm.ne'] at hl
  rw [log_mul (by norm_num) (pow_pos hb 2).ne', log_pow] at hu
  norm_num at hu hl
  constructor <;> linarith only [hu,hl]

theorem order_log_limit :
    Tendsto (fun n : ℕ => log (mPrime n:ℝ) / log (base n:ℝ)) atTop (𝓝 2) := by
  have hl : Tendsto (fun n : ℕ => 2 - log 81 / log (base n:ℝ)) atTop (𝓝 2) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2:ℝ))).sub
      ((tendsto_const_nhds (x := log 81)).div_atTop base_tends)
  have hu : Tendsto (fun n : ℕ => 2 + log 21 / log (base n:ℝ)) atTop (𝓝 2) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (2:ℝ))).add
      ((tendsto_const_nhds (x := log 21)).div_atTop base_tends)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals filter_upwards [eventually_ge_atTop 2,
    base_tends.eventually (eventually_gt_atTop 0)] with n hn hb
  · rw [le_div_iff₀ hb, sub_mul, div_mul_cancel₀ _ hb.ne']
    exact (log_bounds hn).1
  rw [div_le_iff₀ hb, add_mul, div_mul_cancel₀ _ hb.ne']
  exact (log_bounds hn).2

/-- The true quotient order retains exponent 2 in the Sylvester scale. -/
theorem index_log_limit :
    Tendsto (fun n : ℕ => log (index n:ℝ) / log ((syl n:ℝ)-1)) atTop (𝓝 2) := by
  have h := order_log_limit.sub defect_log_limit
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hi : (0:ℝ) < index n := by exact_mod_cast index_pos hn
  have hd : (0:ℝ) < defect n := lt_of_lt_of_le zero_lt_one (defect_one hn)
  have he : (mPrime n:ℝ) = (index n:ℝ) * (defect n:ℝ) := by
    exact_mod_cast (index_mul n).symm
  simp only [he, log_mul hi.ne' hd.ne', base, Int.cast_sub, Int.cast_one]
  ring

end MirrorPeriods.Index
