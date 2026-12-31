module

public import MirrorPeriods.SunsetExtra.Geometry
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power limits, dilations and the Wallis constant
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real

variable {a b p C : ℝ}

def PowerLimit (f : ℕ → ℝ) (p C : ℝ) :=
  Tendsto (fun m : ℕ => (m:ℝ)^p * f m) atTop (𝓝 C)

theorem PowerLimit.dilate {f : ℕ → ℝ} (h : PowerLimit f p C)
    {N : ℕ → ℕ} (ht : Tendsto N atTop atTop) (hb : 0 < b)
    (hr : Tendsto (fun m : ℕ => (N m:ℝ) / m) atTop (𝓝 b)) :
    PowerLimit (fun m => f (N m)) p (C / b^p) := by
  unfold PowerLimit at h ⊢
  apply ((h.comp ht).div (hr.rpow_const (Or.inl hb.ne')) (rpow_pos_of_pos hb p).ne').congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
  have h₁ := (rpow_pos_of_pos (Nat.cast_pos.mpr hm) p).ne'
  rw [Pi.div_apply,Function.comp_apply,div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),div_div_eq_mul_div]
  rw [mul_right_comm,mul_assoc,mul_div_cancel_left₀ _ h₁]

theorem PowerLimit.floor {f : ℕ → ℝ} (h : PowerLimit f p C) (hb : 0 < b) :
    PowerLimit (fun m : ℕ => f ⌊b*m⌋₊) p (C / b^p) :=
  h.dilate (tendsto_nat_floor_mul_atTop b hb) hb
    ((tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop)

theorem PowerLimit.ceil {f : ℕ → ℝ} (h : PowerLimit f p C) (hb : 0 < b) :
    PowerLimit (fun m : ℕ => f ⌈b*m⌉₊) p (C / b^p) :=
  h.dilate (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb)) hb
    ((tendsto_nat_ceil_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop)

theorem geometric_powerLimit {q : ℝ} (hq : 0 < q) (hq' : q < 1) (p : ℝ) :
    PowerLimit (fun m => q^m) p 0 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (-Real.log q)
    (neg_pos.mpr (Real.log_neg hq hq'))
  apply (ht.comp tendsto_natCast_atTop_atTop).congr'
  refine Eventually.of_forall fun m => ?_
  rw [Function.comp_apply,neg_neg,mul_comm (Real.log q),Real.exp_nat_mul,Real.exp_log hq]

theorem central_wallis (m : ℕ) :
    central m ^ 2 * (2*m+1:ℝ) * Wallis.W m = 1 := by
  induction m with
  | zero => norm_num [central,Wallis.W]
  | succ m ih =>
    rw [central_next,Wallis.W_succ,Nat.cast_succ]
    field_simp
    linear_combination (2 * (m:ℝ) + 3) * ih

theorem central_powerLimit : PowerLimit central (1/2) (Real.sqrt π)⁻¹ := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hw := Wallis.tendsto_W_nhds_pi_div_two
  have h : Tendsto (fun m : ℕ => ((2 + (m:ℝ)⁻¹) * Wallis.W m)⁻¹) atTop (𝓝 π⁻¹) := by
    have h' := (ht.const_add 2).mul hw
    simp only [add_zero,mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at h'
    exact h'.inv₀ Real.pi_ne_zero
  rw [← Real.sqrt_inv]
  apply h.sqrt.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h₁ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h₂ := Wallis.W_pos m
  have he : ((2 + (m:ℝ)⁻¹) * Wallis.W m)⁻¹ = (m:ℝ) * central m ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    field_simp
    linear_combination central_wallis m
  rw [he,Real.sqrt_mul h₁.le,Real.sqrt_sq (central_nn m),Real.sqrt_eq_rpow]

theorem compare_deriv_left {f g : ℝ → ℝ} (hf : HasDerivAt f a 1)
    (hg : HasDerivAt g b 1) (he : f 1 = g 1) (hab : b < a) :
    ∀ᶠ t in 𝓝 (1:ℝ), t ≤ 1 → f t ≤ g t := by
  have hs := (hf.sub hg).tendsto_slope.eventually (lt_mem_nhds (sub_pos.mpr hab))
  filter_upwards [eventually_nhdsWithin_iff.mp hs] with t ht
  intro ht'
  rcases ht'.eq_or_lt with rfl|h
  · exact he.le
  have hp : 0 < slope (f-g) 1 t := ht h.ne
  rw [slope_def_field,Pi.sub_apply,Pi.sub_apply,he,sub_self,sub_zero,
    lt_div_iff_of_neg (sub_neg.mpr h),zero_mul] at hp
  exact (sub_neg.mp hp).le

theorem power_deriv_one (a : ℝ) : HasDerivAt (fun t : ℝ => t^a) a 1 := by
  simpa using (hasDerivAt_id' (1:ℝ)).rpow_const (p := a) (Or.inl one_ne_zero)

end MirrorPeriods.Sunset
