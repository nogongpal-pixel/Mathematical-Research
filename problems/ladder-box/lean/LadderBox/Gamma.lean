import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Taylor expansion of the sector prefactor

First derive the convergent series for log Γ(1+t) using the Bohr–Mollerup
limit, the harmonic limit defining Euler's constant, and an absolutely
convergent double sum. This argument adapts the gamma quotient calculation
in Manuscript/LogJ.lean of the Sun 5.2 project to a single gamma factor.
All remainder estimates are on a two-sided neighborhood of 0.
-/

noncomputable section

namespace LadderBox
namespace Sector

open Real Filter Topology Finset Asymptotics

local notation "γ" => Real.eulerMascheroniConstant

private def logTerm (x : ℝ) : ℝ := -log (1+x) + x

private theorem logTerm_div (t : ℝ) (ht : |t| < 1) (k : ℕ) :
    logTerm (t / ↑(k+1)) =
      -(log (t+1+k) - log (1+k)) + t * ((k:ℝ)+1)⁻¹ := by
  have h (x : ℝ) (hx : 0 < x+1) :
      log (1+x/((k:ℝ)+1)) = log (x+1+k) - log (1+k) := by
    rw [← log_div (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)).ne' (by positivity)]
    congr 1
    field_simp
    ring
  have ht₀ := (abs_lt.mp ht).1
  rw [logTerm, Nat.cast_add, Nat.cast_one, h _ (by linarith), div_eq_mul_inv]

open Real.BohrMollerup in
private theorem tendsto_logGamma (t : ℝ) (ht : |t| < 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+2), logTerm (t/k))
      atTop (𝓝 (log (Gamma (t+1)) + t*γ)) := by
  have ht₀ := (abs_lt.mp ht).1
  have h₁ := tendsto_log_gamma (show 0 < t+1 by linarith)
  have h₀ := tendsto_log_gamma (show (0:ℝ) < 1 by norm_num)
  have hh := tendsto_harmonic_sub_log.add tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (h₁.sub h₀).add (hh.const_mul t)
  rw [Gamma_one, log_one, sub_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [show n + 2 = n + 1 + 1 by rfl, sum_range_succ']
  simp only [logGammaSeq, logTerm_div t ht, sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
    ← mul_sum, Nat.cast_zero, div_zero, show logTerm 0 = 0 by simp [logTerm]]
  rw [sum_range_succ (fun i : ℕ => ((i:ℝ)+1)⁻¹)]
  simp [harmonic, one_div]
  ring

private def powerTerm (x : ℝ) (k : ℕ) : ℝ := (-1:ℝ)^k / (k:ℝ) * x^k

private theorem logTerm_series (x : ℝ) (hx : |x| < 1) :
    HasSum (fun m : ℕ => powerTerm x (m+2)) (logTerm x) := by
  have h₁ : HasSum (fun m : ℕ => powerTerm x (m+1)) (-log (1+x)) := by
    have hh := hasSum_pow_div_log_of_abs_lt_one (x := -x) (by rwa [abs_neg])
    simp only [sub_neg_eq_add] at hh
    refine hh.congr_fun fun m => ?_
    simp only [powerTerm, Nat.cast_succ, ← neg_one_mul x, mul_pow]
    ring
  simpa only [sum_range_one, show powerTerm x (0+1) = -x by simp [powerTerm],
    sub_neg_eq_add, logTerm] using (hasSum_nat_add_iff' 1).mpr h₁

private theorem div_powerTerm (t : ℝ) (m n : ℕ) :
    powerTerm (t / n) (m+2) = powerTerm t (m+2) * (1 / (n:ℝ)^(m+2)) := by
  simp only [powerTerm, div_pow]
  ring

private theorem double_summable (t : ℝ) (ht : |t| < 1) :
    Summable (Function.uncurry (fun m n : ℕ => powerTerm (t / n) (m+2))) := by
  have h := (logTerm_series t ht).summable.norm.mul_of_nonneg
    hasSum_zeta_two.summable (fun _ => norm_nonneg _) (fun n => by dsimp; positivity)
  refine Summable.of_norm_bounded h (fun ⟨m, n⟩ => ?_)
  simp only [Function.uncurry_apply_pair, div_powerTerm, norm_mul, Real.norm_of_nonneg
    (show 0 ≤ 1 / (n:ℝ)^(m+2) by positivity)]
  cases n with
  | succ n =>
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by simp) (Nat.le_add_left 2 m))) (norm_nonneg _)
  | zero => simp

private theorem row_sum (t : ℝ) (ht : |t| < 1) :
    ∑' (n : ℕ) (m : ℕ), powerTerm (t / n) (m+2) = log (Gamma (t+1)) + t*γ := by
  have h := ((double_summable t ht).comp_injective Prod.swap_injective).prod
  refine tendsto_nhds_unique
    ((h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).congr'
      (Eventually.of_forall fun n => ?_)) (tendsto_logGamma t ht)
  refine sum_congr rfl fun k _ => (logTerm_series (t/k) ?_).tsum_eq
  cases k with
  | succ k =>
    rw [abs_div, abs_of_nonneg (show 0 ≤ ((k+1:ℕ):ℝ) by positivity)]
    exact (div_le_self (abs_nonneg _) (by simp)).trans_lt ht
  | zero => norm_num

/-- Real zeta values at natural numbers, used only at indices at least two.
As in the Basel sum in mathlib, the term at zero is zero. -/
def zetaNat (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^k

/-- The convergent Taylor series of log Γ(1+t) + γ t. The summation index is `k = m + 2`. -/
theorem logGamma_series (t : ℝ) (ht : |t| < 1) :
    HasSum (fun m : ℕ =>
      let k := m+2
      (-1:ℝ)^k * zetaNat k / (k:ℝ) * t^k) (log (Gamma (t+1)) + t*γ) := by
  have hh := double_summable t ht
  rw [← row_sum t ht, hh.tsum_comm]
  refine hh.prod.hasSum.congr_fun fun m => ?_
  simp only [Function.uncurry_apply_pair, div_powerTerm, tsum_mul_left, zetaNat]
  rw [powerTerm]
  ring

theorem zetaNat_two : zetaNat 2 = π^2/6 := hasSum_zeta_two.tsum_eq

private def coeff (k : ℕ) : ℝ :=
  (-1:ℝ)^k * zetaNat k / (k:ℝ)

private theorem logGamma_tail (t : ℝ) (ht : |t| < 1) :
    HasSum (fun m : ℕ => coeff (m+4) * t^(m+4))
      (log (Gamma (t+1)) + t*γ - (zetaNat 2/2*t^2 - zetaNat 3/3*t^3)) := by
  have h : HasSum (fun m : ℕ => coeff (m+2) * t^(m+2)) (log (Gamma (t+1)) + t*γ) := logGamma_series t ht
  convert (hasSum_nat_add_iff' 2).mpr h using 1
  norm_num [sum_range_succ, coeff]
  ring

/-- The explicit cubic truncation, bounded on both sides of zero. -/
theorem logGamma_cubic :
    (fun t => log (Gamma (t+1)) + t*γ - (zetaNat 2/2*t^2 - zetaNat 3/3*t^3))
      =O[𝓝 (0:ℝ)] (fun t => t^4) := by
  have hm := ((logGamma_tail (1/12) (by norm_num)).summable.norm.mul_right (12^4)).hasSum
  apply Asymptotics.IsBigO.of_bound (∑' m : ℕ, ‖coeff (m+4) * (1/12)^(m+4)‖ * 12^4)
  filter_upwards [continuous_abs.continuousAt.eventually
    (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1/12))] with t ht
  refine (logGamma_tail t (by linarith)).norm_le_of_bounded (hm.mul_right _) fun m => ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (t ^ (m+4)), abs_pow, pow_add |t|,
    ← mul_assoc, Real.norm_of_nonneg (show 0 ≤ (1/12:ℝ)^(m+4) by positivity)]
  rw [pow_add (1/12:ℝ), mul_assoc _ _ ((12:ℝ)^4), mul_assoc _ _ ((12:ℝ)^4),
    show (1/12:ℝ)^4 * 12^4 = 1 by norm_num, mul_one, Real.norm_eq_abs (t^4), abs_pow]
  gcongr

private theorem exp_error {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝 0) (𝓝 0)) :
    (fun q => exp (f q) - (1 + f q + f q^2/2 + f q^3/6)) =O[𝓝 (0:ℝ)] (fun q => f q^4) := by
  apply IsBigO.of_bound 1
  filter_upwards [hf.abs.eventually (ge_mem_nhds (by simp : |(0:ℝ)| < 1))] with q hq
  have hh := Real.exp_bound hq (by decide : 0 < 4)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  simpa only [Real.norm_eq_abs, abs_pow, one_mul] using
    hh.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

private theorem exp_stable {f p : ℝ → ℝ} (hp : ContinuousAt p 0)
    (h : (fun q => f q - p q) =O[𝓝 (0:ℝ)] (fun q => q^4)) :
    (fun q => exp (f q) - exp (p q)) =O[𝓝 (0:ℝ)] (fun q => q^4) := by
  have ht : Tendsto (fun q => f q - p q) (𝓝 0) (𝓝 0) :=
    h.trans_tendsto (by simpa using (continuous_id'.pow 4 : Continuous (fun t : ℝ => t^4)).tendsto 0)
  have he : (fun q => exp (f q - p q) - 1) =O[𝓝 (0:ℝ)] (fun q => f q - p q) := by
    apply IsBigO.of_bound 2
    filter_upwards [ht.abs.eventually (ge_mem_nhds (by simp : |(0:ℝ)| < 1))] with q hq
    exact Real.abs_exp_sub_one_le hq
  have hb := (he.trans h).mul ((Real.continuous_exp.continuousAt.comp hp).tendsto.isBigO_one ℝ)
  simpa only [Function.comp_def, sub_mul, ← Real.exp_add, sub_add_cancel, one_mul, mul_one] using hb

private theorem continuous_times_fourth {r : ℝ → ℝ} (hr : ContinuousAt r 0) :
    (fun q => r q*q^4) =O[𝓝 (0:ℝ)] (fun q => q^4) := by
  simpa only [one_mul] using (hr.tendsto.isBigO_one ℝ).mul
    (isBigO_refl (fun q : ℝ => q^4) (𝓝 0))

/-- Exponentiating any cubic expansion with zero constant coefficient. -/
theorem exp_cubic {f : ℝ → ℝ} {a b c : ℝ}
    (h : (fun q => f q - (q*a + q^2*b + q^3*c)) =O[𝓝 (0:ℝ)] (fun q => q^4)) :
    (fun q => exp (f q) -
      (1 + q*a + q^2*(b + a^2/2) + q^3*(c + a*b + a^3/6))) =O[𝓝 (0:ℝ)] (fun q => q^4) := by
  let p (q : ℝ) := q*a + q^2*b + q^3*c
  have hp : ContinuousAt p 0 := by unfold p; fun_prop
  have he := exp_stable (p := p) hp h
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa [p] using hp.tendsto
  have hp₄ := continuous_times_fourth (r := fun q => (a+q*b+q^2*c)^4) (by fun_prop)
  have hx := (exp_error ht).trans
    (hp₄.congr_left (f₂ := fun q => p q^4) (fun q => by unfold p; ring))
  have hr := continuous_times_fourth (r := fun q =>
    ((b+q*c)^2 + 2*a*c)/2 +
    (b+q*c)*((a+q*b+q^2*c)^2 + a*(a+q*b+q^2*c) + a^2)/6) (by fun_prop)
  exact ((he.add hx).add hr).congr_left fun q => by unfold p; ring

private theorem scaled_logGamma (a : ℝ) :
    (fun q => log (Gamma (a*q+1)) + a*q*γ -
      (zetaNat 2/2*(a*q)^2 - zetaNat 3/3*(a*q)^3))
      =O[𝓝 (0:ℝ)] (fun q => q^4) := by
  have h : Tendsto (fun q => a*q) (𝓝 (0:ℝ)) (𝓝 0) :=
    by simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul a
  exact (logGamma_cubic.comp_tendsto h).trans
    ((continuous_times_fourth (r := fun _ => a^4) continuousAt_const).congr_left
      fun q => (mul_pow a q 4).symm)

private theorem eventually_pos (a : ℝ) :
    ∀ᶠ q in 𝓝 (0:ℝ), 0 < Gamma (a*q + 1) := by
  have h : ContinuousAt (fun q => a*q + 1) (0:ℝ) := by fun_prop
  exact (h.eventually (eventually_gt_nhds (by simp : 0 < a*0 + 1))).mono
    (fun _ hq => Gamma_pos_of_pos hq)

/-- Sector factor from equation (3), with L = log x. -/
def G (n k : ℕ) (L q : ℝ) :=
  exp (q*(2*k-n)*L - n*γ*q) * Gamma (1-2*k*q) *
    Gamma (1+q)^k * Gamma (1-q)^(n-k)

private def logG (n k : ℕ) (L q : ℝ) :=
  q*(2*k-n)*L - n*γ*q + log (Gamma (-2*k*q+1)) +
    k*log (Gamma (1*q+1)) + ((n-k:ℕ):ℝ)*log (Gamma (-1*q+1))

private theorem G_eq (n k : ℕ) (L : ℝ) :
    (fun q => exp (logG n k L q)) =ᶠ[𝓝 (0:ℝ)] G n k L := by
  filter_upwards [eventually_pos (-2*(k:ℝ)), eventually_pos 1, eventually_pos (-1)]
    with q hk hp hm
  rw [logG, Real.exp_add, Real.exp_add, Real.exp_add,
    exp_nat_mul, exp_nat_mul, exp_log hk, exp_log hp, exp_log hm, G,
    show -2*(k:ℝ)*q+1 = 1-2*k*q by ring, show 1*q+1 = 1+q by ring, show -1*q+1 = 1-q by ring]

private theorem logG_cubic {n k : ℕ} (hk : k ≤ n) (L : ℝ) :
    (fun q => logG n k L q -
      (q*((2*(k:ℝ)-n)*L) + q^2*((2*(k:ℝ)^2+n/2)*zetaNat 2)
        + q^3*((8*(k:ℝ)^3+n-2*k)*zetaNat 3/3)))
      =O[𝓝 (0:ℝ)] (fun q => q^4) := by
  have h := ((scaled_logGamma (-2*(k:ℝ))).add
    ((scaled_logGamma 1).const_mul_left (k:ℝ))).add
      ((scaled_logGamma (-1)).const_mul_left ((n-k:ℕ):ℝ))
  refine h.congr_left fun q => ?_
  rw [logG, Nat.cast_sub hk]
  ring

/-- Section 2. Two-sided asymptotic expansion of the actual gamma product,
valid at every fixed loop order and sign count, including k = 0 and k = n. -/
theorem G_cubic {n k : ℕ} (hk : k ≤ n) (L : ℝ) :
    let B := 2*(k:ℝ)-n
    (fun q => G n k L q -
      (1 + q*B*L
        + q^2*((2*(k:ℝ)^2+n/2)*zetaNat 2 + B^2*L^2/2)
        + q^3*((8*(k:ℝ)^3+n-2*k)*zetaNat 3/3
          + B*(2*(k:ℝ)^2+n/2)*zetaNat 2*L + B^3*L^3/6)))
      =O[𝓝 (0:ℝ)] (fun q => q^4) := by
  refine (exp_cubic (logG_cubic hk L)).congr' ?_ EventuallyEq.rfl
  filter_upwards [G_eq n k L] with q hq
  rw [hq]
  ring

/-- Gamma normalization under the square root in Section 7. -/
def rGamma (ε : ℝ) :=
  exp (γ*ε) * Gamma (1+ε) * Gamma (1-ε)^2 / Gamma (1-2*ε)

private def logInv (n : ℕ) (ε : ℝ) :=
  n*(log (Gamma (-2*ε+1)) -
    (γ*ε + log (Gamma (1*ε+1)) + 2*log (Gamma (-1*ε+1))))

private theorem rGamma_eq (n : ℕ) :
    (fun ε => exp (logInv n ε)) =ᶠ[𝓝 (0:ℝ)] fun ε => (rGamma ε)⁻¹ ^ n := by
  filter_upwards [eventually_pos (-2), eventually_pos 1, eventually_pos (-1)] with ε h₂ hp hm
  rw [logInv, exp_nat_mul, exp_sub, exp_add, exp_add, exp_log h₂, exp_log hp,
    show (2:ℝ) = ↑(2:ℕ) by norm_num, exp_nat_mul, exp_log hm, rGamma,
    inv_div, Nat.cast_ofNat, show -2*ε+1 = 1-2*ε by ring, show 1*ε+1 = 1+ε by ring,
    show -1*ε+1 = 1-ε by ring]

private theorem logInv_cubic (n : ℕ) :
    (fun ε => logInv n ε -
      (ε*0 + ε^2*(n*zetaNat 2/2) + ε^3*(7*n*zetaNat 3/3)))
      =O[𝓝 (0:ℝ)] (fun ε => ε^4) := by
  have h := ((scaled_logGamma (-2)).sub
    ((scaled_logGamma 1).add ((scaled_logGamma (-1)).const_mul_left 2))).const_mul_left (n:ℝ)
  exact h.congr_left fun ε => by unfold logInv; ring

/-- The reciprocal rGamma correction used for each loop order in Section 7. -/
theorem rGamma_cubic (n : ℕ) :
    (fun ε => (rGamma ε)⁻¹ ^ n -
      (1 + n*zetaNat 2/2*ε^2 + 7*n*zetaNat 3/3*ε^3)) =O[𝓝 (0:ℝ)] (fun ε => ε^4) := by
  refine (exp_cubic (logInv_cubic n)).congr' ?_ EventuallyEq.rfl
  filter_upwards [rGamma_eq n] with ε hε
  rw [hε]
  ring

private theorem prod_split {n k : ℕ} (hk : k ≤ n) (q : ℝ) :
    (∏ i : Fin n, Gamma (1 + (if i.val < k then 1 else -1)*q)) =
      Gamma (1+q)^k * Gamma (1-q)^(n-k) := by
  let f (i : ℕ) := Gamma (1 + (if i < k then 1 else -1)*q)
  have h := Finset.prod_range_add f k (n-k)
  rw [Nat.add_sub_of_le hk] at h
  rw [Fin.prod_univ_eq_prod_range f n, h]
  have hl : (∏ x ∈ range k, f x) = ∏ _x ∈ range k, Gamma (1+q) :=
    prod_congr rfl fun x hx => by simp [f, mem_range.mp hx]
  have hr : (∏ x ∈ range (n-k), f (k+x)) = ∏ _x ∈ range (n-k), Gamma (1-q) :=
    prod_congr rfl fun x _ => by simp [f, sub_eq_add_neg]
  rw [hl, hr, prod_const, prod_const, card_range, card_range]

/-- Identification of the product of the one-coordinate gamma integrals,
including the extra coordinate indexed by none. This algebraic identity
does not need a small-q hypothesis. -/
theorem prod_gamma_eq_G {n k : ℕ} (hk : k ≤ n) (β : Option (Fin n) → ℝ)
    (h₀ : β none = -2*(k:ℝ)) (hβ : ∀ i : Fin n, β (some i) = if i.val < k then 1 else -1)
    (L q : ℝ) :
    exp (q*(2*k-n)*L - n*γ*q) * (∏ i, Gamma (1+β i*q)) = G n k L q := by
  rw [Fintype.prod_option, h₀, show 1+ -2*(k:ℝ)*q = 1-2*k*q by ring]
  simp only [hβ, prod_split hk, G, mul_assoc]

end Sector
end LadderBox

end
