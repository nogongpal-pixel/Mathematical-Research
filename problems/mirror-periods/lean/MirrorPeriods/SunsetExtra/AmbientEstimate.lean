module

public import MirrorPeriods.SunsetExtra.AmbientSpread

/-!
# Growth estimates for damped products on each complex domain
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped Real


variable {n : ℕ} {t : ℂ} {x y θ M δ : ℝ}

theorem bI_root_bound (n : ℕ) (t : ℂ) :
    ‖besselI (t / (n:ℂ)^2)‖ ≤ Real.exp (2 * (spread t / n)) := by
  let w := Complex.sqrt t
  have hs : w^2 = t := complex_root_sq t
  have hb := besselI_bound (w/(n:ℂ))
  rw [div_pow, hs, Complex.div_natCast_re, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at hb
  rwa [← spread_sq w, hs] at hb

theorem bProduct_bound (hn : 0 < n) (j : ℕ) (t : ℂ) :
    ‖bProduct n j t‖ ≤ Real.exp (2 * spread t) * (1 + 2 * Real.sqrt ‖t‖)^n := by
  let w := Complex.sqrt t
  have hs : w^2 = t := complex_root_sq t
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hprod : ‖bProduct n j t‖ ≤ ∏ _i : Fin n,
      Real.exp (2*|(w/(n:ℂ)).re|) * (1 + 2*‖w/(n:ℂ)‖) := by
    refine (Finset.norm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    intro i _
    rw [← hs, ← div_pow]
    exact bessel_bound _ _
  rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul,
    Complex.div_natCast_re, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), norm_div,
    Complex.norm_natCast, ← spread_sq w, hs] at hprod
  have he : (n:ℝ) * (2 * (spread t / n)) = 2 * spread t := by
    field_simp
  rw [he] at hprod
  have hw : Real.sqrt ‖t‖ = ‖w‖ := by rw [← hs, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  rw [hw]
  refine hprod.trans ?_
  gcongr; exact div_le_self (norm_nonneg _) hp

theorem double_sqrt_le (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt x * Real.sqrt y ≤ x + y := by
  nlinarith only [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem spread_scaled (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : spread t ≤ θ) :
    2 * spread (t*x*y) ≤ θ*(x+y) := by
  rw [spread_scale _ hy, spread_scale _ hx,
    show 2*(spread t*Real.sqrt x*Real.sqrt y) = spread t*(2*Real.sqrt x*Real.sqrt y) by ring]
  exact mul_le_mul ht (double_sqrt_le hx hy) (by positivity) ((spread_nn _).trans ht)

theorem norm_scaled (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : Real.sqrt ‖t‖ ≤ M) :
    2 * Real.sqrt ‖t*x*y‖ ≤ M*(x+y) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hx, Real.norm_of_nonneg hy, Real.sqrt_mul' _ hy, Real.sqrt_mul' _ hx,
    show 2*(Real.sqrt ‖t‖*Real.sqrt x*Real.sqrt y) =
      Real.sqrt ‖t‖*(2*Real.sqrt x*Real.sqrt y) by ring]
  exact mul_le_mul hM (double_sqrt_le hx hy) (by positivity) ((Real.sqrt_nonneg _).trans hM)

theorem bProduct_scaled (hn : 0 < n) (j : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : spread t ≤ θ) (hM : Real.sqrt ‖t‖ ≤ M) :
    ‖bProduct n j (t*x*y)‖ ≤ Real.exp (θ*(x+y)) * (1 + M*(x+y))^n := by
  refine (bProduct_bound hn j _).trans ?_
  exact mul_le_mul (Real.exp_le_exp.mpr (spread_scaled hx hy ht))
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_scaled hx hy hM) 1) _)
    (by positivity) (Real.exp_pos _).le

theorem absorb_linear (hM : 0 ≤ M) (hδ : 0 < δ) (hx : 0 ≤ x) :
    1 + M*x ≤ (1 + M/δ) * Real.exp (δ*x) := by
  rw [add_mul, one_mul]
  refine add_le_add (Real.one_le_exp (by positivity)) ?_
  have h : M*x = M/δ*(δ*x) := by field_simp
  rw [h]; exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)

theorem absorb_power (n : ℕ) (hM : 0 ≤ M) (hδ : 0 < δ) (hx : 0 ≤ x) :
    Real.exp (θ*x) * (1 + M*x)^n ≤
      (1 + M/δ)^n * Real.exp ((θ+n*δ)*x) := by
  have hp := pow_le_pow_left₀ (by positivity) (absorb_linear hM hδ hx) n
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos (θ*x)).le).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, add_mul, mul_assoc]

theorem bProduct_growth (hn : 0 < n) (hθ : θ < 1) (hM : 0 ≤ M) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ j t (x y : ℝ), 0 ≤ x → 0 ≤ y →
      spread t ≤ θ → Real.sqrt ‖t‖ ≤ M →
      ‖bProduct n j (t*x*y)‖ ≤ C * Real.exp ((1-δ)*(x+y)) := by
  let d := (1-θ)/(2*n)
  have hd : 0 < d := div_pos (sub_pos.mpr hθ) (by positivity)
  refine ⟨(1-θ)/2, (1+M/d)^n, half_pos (sub_pos.mpr hθ), by positivity, ?_⟩
  intro j t x y hx hy ht hm
  have he : θ+n*d = 1-(1-θ)/2 := by
    unfold d
    field_simp
    ring
  rw [← he]
  exact (bProduct_scaled hn j hx hy ht hm).trans (absorb_power n hM hd (add_nonneg hx hy))

end MirrorPeriods.Sunset