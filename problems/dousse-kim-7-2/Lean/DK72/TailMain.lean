import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The positive contribution from the central Fourier interval. -/

namespace DK72

open Real Set MeasureTheory
noncomputable section

private theorem small_sin (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/5) :
    99/100 * x ≤ sin x := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he]
  · have h := sin_gt_sub_cube hp (show x ≤ 1 by linarith only [hu])
    have hsq := pow_le_pow_left₀ hx hu 2
    linarith only [h, mul_le_mul_of_nonneg_left hsq hx]

private theorem sin_sq_lower (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2/5) :
    49/50 * x^2 ≤ 4 * sin (x/2)^2 := by
  have hs := small_sin (x/2) (by positivity) (by linarith only [hu])
  have h₂ := pow_le_pow_left₀ (by positivity) hs 2
  linarith only [h₂, sq_nonneg x]

private def lowerFun (r c x : ℝ) : ℝ := 49/50 * x^2 * (c * (1-r^2*x^2/8))

private theorem lower_integral (r c t : ℝ) :
    (∫ x in (0 : ℝ)..t, lowerFun r c x) =
      49/50 * c * (t^3/3 - r^2/8 * (t^5/5)) := by
  have eq : lowerFun r c = fun x : ℝ => 49/50 * c * (x^2 - r^2/8 * x^4) := by
    funext x
    unfold lowerFun
    ring
  have h1 : Continuous (fun x : ℝ => x^2) := by fun_prop
  have h2 : Continuous (fun x : ℝ => r^2/8 * x^4) := by fun_prop
  rw [eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num

private theorem lower_identity {r : ℝ} (hr : 0 < r) (c : ℝ) :
    r^3 * (∫ θ in (0 : ℝ)..(5/(2*r)), lowerFun r c θ) =
    4165/1536 * c := by
  rw [lower_integral]
  field_simp
  ring

private theorem cutoff_fits {m n L : ℝ} (hm : 1 ≤ m) (hn : 100 ≤ n) (hL : 3 ≤ L) :
    5/(2*n*√m) ≤ 2/5 ∧ 5/(2*n*√m) ≤ L/n := by
  have hm' := one_le_sqrt.mpr hm
  have hn₀ : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hm₀ : 0 < √m := lt_of_lt_of_le zero_lt_one hm'
  rw [div_le_iff₀ (by positivity), div_le_div_iff₀ (by positivity) hn₀]
  have hmn := le_mul_of_one_le_right hn₀.le hm'
  have hL' := mul_le_mul_of_nonneg_right hL (show 0 ≤ n*√m by positivity)
  constructor <;> linarith only [hn, hmn, hL']

private theorem increase_cutoff (g f : ℝ → ℝ) (δ t : ℝ)
    (hg : Continuous g) (hf : Continuous f) (hδ : 0 ≤ δ) (hδt : δ ≤ t)
    (hlo : ∀ θ ∈ Icc 0 δ, g θ ≤ f θ)
    (hpos : ∀ θ ∈ Icc 0 t, 0 ≤ f θ) :
    (∫ θ in (0:ℝ)..δ, g θ) ≤ ∫ θ in (0:ℝ)..t, f θ :=
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) hδ
    (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hlo
  have h₂ : 0 ≤ ∫ θ in δ..t, f θ :=
    intervalIntegral.integral_nonneg hδt (fun θ hθ => hpos θ ⟨hδ.trans hθ.1,hθ.2⟩)
  (h₁.trans (le_add_of_nonneg_right h₂)).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _))

theorem main_integral_exact_lower {m n L : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hn : 100 ≤ n) (hL : 3 ≤ L) (hf : Continuous f)
    (hpos : ∀ θ ∈ Icc 0 (L/n), 0 ≤ f θ)
    (hlower : ∀ θ ∈ Icc 0 (5/(2*n*√m)), f 0 * (1-m*n^2*θ^2/8) ≤ f θ) :
    4165/1536 * f 0 ≤
      n^3*m*√m * (∫ θ in (0:ℝ)..(L/n), 4*sin (θ/2)^2 * f θ) := by
  have hm₀ : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hn₀ : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hδ : 0 ≤ 5/(2*n*√m) := by positivity
  have ht := cutoff_fits hm hn hL
  have hscale : n^3*m*√m = (n*√m)^3 := by
    rw [mul_pow, pow_succ (√m) 2, sq_sqrt hm₀.le, mul_assoc]
  have hvariance : (n*√m)^2 = m*n^2 := by rw [mul_pow, sq_sqrt hm₀.le, mul_comm]
  have hpiece : (∫ θ in (0 : ℝ)..(5/(2*n*√m)), lowerFun (n*√m) (f 0) θ) ≤
      ∫ θ in (0:ℝ)..(L/n), 4*sin (θ/2)^2 * f θ := by
    refine increase_cutoff _ _ _ _ ?_ ?_ hδ ht.2 ?_ ?_
    · exact show Continuous (fun θ : ℝ =>
        49/50*θ^2 * (f 0 * (1-(n*√m)^2*θ^2/8))) by fun_prop
    · fun_prop
    · intro θ hθ
      have hfθ : 0 ≤ f θ := hpos θ ⟨hθ.1, hθ.2.trans ht.2⟩
      rw [lowerFun, hvariance]
      exact (mul_le_mul_of_nonneg_left (hlower θ hθ) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (sin_sq_lower θ hθ.1 (hθ.2.trans ht.1)) hfθ)
    · exact fun θ hθ => mul_nonneg (by positivity) (hpos θ hθ)
  rw [hscale, ← lower_identity (show 0 < n*√m by positivity) (f 0), ← mul_assoc 2 n]
  exact mul_le_mul_of_nonneg_left hpiece (by positivity)

theorem main_integral_strict {m n L : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hn : 100 ≤ n) (hL : 3 ≤ L) (hf : Continuous f) (hf0 : 0 < f 0)
    (hpos : ∀ θ ∈ Icc 0 (L/n), 0 ≤ f θ)
    (hlower : ∀ θ ∈ Icc 0 (5/(2*n*√m)), f 0 * (1-m*n^2*θ^2/8) ≤ f θ) :
    5/2 * f 0 < n^3*m*√m * (∫ θ in (0:ℝ)..(L/n), 4*sin (θ/2)^2 * f θ) :=
  (mul_lt_mul_of_pos_right (by norm_num : (5/2:ℝ) < 4165/1536) hf0).trans_le
    (main_integral_exact_lower hm hn hL hf hpos hlower)

theorem main_integral_lower {m n L : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hn : 100 ≤ n) (hL : 3 ≤ L) (hf : Continuous f) (hf0 : 0 < f 0)
    (hpos : ∀ θ ∈ Icc 0 (L/n), 0 ≤ f θ)
    (hlower : ∀ θ ∈ Icc 0 (5/(2*n*√m)), f 0 * (1-m*n^2*θ^2/8) ≤ f θ) :
    5/2 * f 0 ≤ n^3*m*√m * (∫ θ in (0:ℝ)..(L/n), 4*sin (θ/2)^2 * f θ) :=
  (main_integral_strict hm hn hL hf hf0 hpos hlower).le

end
end DK72
