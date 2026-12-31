module

public import MirrorPeriods.SunsetExtra.MomentLimit
public import Mathlib.Analysis.PSeries

/-!
# Integrability of fractional powers of the reciprocal gap
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real

variable {n : ℕ} {q s : ℝ}

private def weighted (q : ℝ) (s : ℝ) (m : ℕ) := ((m:ℝ)+1)^q * s^m

private theorem weighted_nn (hs : 0 ≤ s) (q : ℝ) (m : ℕ) : 0 ≤ weighted q s m := by
  unfold weighted
  positivity

private theorem weighted_summable (hs : 0 ≤ s) (hs' : s < 1) (hq : 0 ≤ q) :
    Summable (weighted q s) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one ⌈q⌉₊
    (show ‖s‖ < 1 by rwa [Real.norm_of_nonneg hs])
  apply Summable.of_norm_bounded_eventually (h.mul_left ((2:ℝ)^q))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_of_nonneg (weighted_nn hs q m),weighted,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine (rpow_le_rpow (by positivity) (show (m:ℝ)+1 ≤ 2*m by linarith) hq).trans ?_
  rw [mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_exponent_le hm' (Nat.le_ceil q)).trans_eq
    (rpow_natCast _ _)) (by positivity)

private theorem weighted_lower (hs : 0 ≤ s) (hs' : s < 1) (hq : 0 ≤ q) :
    ((1-s)⁻¹ / 2)^(q+1) ≤ ∑' m, weighted q s m := by
  let y := (1-s)⁻¹ / 2
  let N := ⌊y⌋₊
  have hp := sub_pos.mpr hs'
  have hy : 0 < y := by unfold y; positivity
  have hn : (N:ℝ) ≤ y := Nat.floor_le hy.le
  have hN : (1:ℝ)/2 ≤ s^N := by
    have h₁ := one_add_mul_le_pow (show -2 ≤ s-1 by linarith) N
    rw [add_sub_cancel] at h₁
    have he : y * (1-s) = 1/2 := by unfold y; field_simp
    linarith only [h₁,he,mul_le_mul_of_nonneg_right hn hp.le]
  have he : y^(q+1) = ∑' m : ℕ, y^q * (1/2) * s^m := by
    rw [tsum_mul_left,tsum_geometric_of_lt_one hs hs',rpow_add_one hy.ne']
    unfold y
    ring
  change y^(q+1) ≤ _
  rw [he]
  refine Summable.tsum_le_tsum_of_inj (fun m => m+N) (by intro i j h; exact Nat.add_right_cancel h)
    (fun m _ => weighted_nn hs q m) ?_ ((summable_geometric_of_lt_one hs hs').mul_left _)
    (weighted_summable hs hs' hq)
  intro m
  rw [weighted,pow_add,mul_comm (s^m),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl : y ≤ ((m+N:ℕ):ℝ)+1 := by
    push_cast
    have h₁ : y < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact mul_le_mul (rpow_le_rpow hy.le hl hq) hN (by norm_num) (by positivity)

theorem weighted_moment_sum (hn : 4 ≤ n) (hq : 0 ≤ q) (hq' : q + 1 < alpha n) :
    Summable (fun m : ℕ => ((m:ℝ)+1)^q * moment n m) := by
  have hs := Real.summable_nat_rpow.mpr (show q - alpha n < -1 by linarith)
  apply Summable.of_norm_bounded_eventually
    (hs.mul_left ((2:ℝ)^q * (walkConstant n + 1)))
  have hlim := moment_powerLimit hn
  unfold PowerLimit at hlim
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)),eventually_ge_atTop 1] with m hm hm'
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm'
  have hp' := zero_lt_one.trans_le hp
  have h := moment_nn n m
  have h₁ := rpow_le_rpow (by positivity) (show (m:ℝ)+1 ≤ 2*m by linarith) hq
  rw [mul_rpow (by norm_num) hp'.le] at h₁
  rw [Real.norm_of_nonneg (by positivity),rpow_sub hp']
  apply (mul_le_mul_of_nonneg_right h₁ h).trans
  rw [← mul_div_assoc,le_div_iff₀ (rpow_pos_of_pos hp' _)]
  linear_combination ((2:ℝ)^q * (m:ℝ)^q) * le_of_lt hm

private theorem weighted_integrable (hn : 4 ≤ n) (hq : 0 ≤ q) (hq' : q + 1 < alpha n) :
    Integrable (fun x => ∑' m, weighted q (scaled x) m) (torus n) := by
  let F := fun m (x : Angles n) => weighted q (scaled x) m
  have hi : ∀ m, Integrable (F m) (torus n) :=
    fun _ => int_torus (by unfold F weighted; fun_prop)
  have he : ∀ m, ∫ x, ‖F m x‖ ∂torus n = ((m:ℝ)+1)^q * moment n m := by
    intro m
    simp_rw [F,Real.norm_of_nonneg (weighted_nn (scaled_nn _) q m),weighted,
      integral_const_mul,moment]
  have hs : Summable (fun m => ∫ x, ‖F m x‖ ∂torus n) := by
    simpa only [he] using! weighted_moment_sum hn hq hq'
  have ht := integral_tsum_of_summable_integral_norm hi hs
  by_contra h
  have hp := (weighted_moment_sum hn hq hq').le_tsum 0
    (fun m _ => mul_nonneg (by positivity) (moment_nn _ _))
  rw [integral_undef h] at ht
  simp only [F,weighted,integral_const_mul] at ht
  unfold moment at hp
  rw [ht] at hp
  norm_num at hp

/-- Every fractional reciprocal moment below the critical exponent is finite. -/
theorem reciprocal_rpow_integrable (hn : 4 ≤ n) {b : ℝ} (hb : 1 ≤ b) (hb' : b < alpha n) :
    Integrable (fun x => (reciprocal x)^b) (torus n) := by
  obtain ⟨q,hq,rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ b = q+1 := ⟨b-1,sub_nonneg.mpr hb,by ring⟩
  apply ((weighted_integrable hn hq hb').const_mul ((2:ℝ)^(q+1))).mono'
  · exact Measurable.aestronglyMeasurable (by unfold reciprocal; fun_prop)
  filter_upwards [scaled_lt_ae hn] with x hx
  have hp := sub_pos.mpr hx
  have h := weighted_lower (scaled_nn x) hx hq
  rw [div_rpow (by positivity) (by norm_num),div_le_iff₀' (by positivity)] at h
  simpa only [reciprocal,Real.norm_of_nonneg (show 0 ≤ ((1-scaled x)⁻¹)^(q+1) by positivity)] using h

end MirrorPeriods.Sunset
