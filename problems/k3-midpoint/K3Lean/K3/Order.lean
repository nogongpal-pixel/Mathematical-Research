import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter
namespace K3

/-- Choose ε = 40 / r² and N = ⌊r⌋, where r is the sixth root of k. -/
theorem power_rate {d : ℕ → ℕ → ℝ}
    (hd : ∀ (k m : ℕ), 0 < k → 0 < m → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      12 * (1 / (k:ℝ) + 1 / (m:ℝ)) < ε^3 / 2048 →
        ∀ N : ℕ, 0 < N → d k m ≤ 16 / (N:ℝ) + 4 * (N:ℝ) * ε) :
    ∀ k m : ℕ, 10^6 ≤ k → k ≤ m → d k m ≤ 200 / (k:ℝ)^((1:ℝ) / 6) := by
  intro k m hk hm
  have hk0 : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk0
  let r := (k:ℝ)^((1:ℝ) / 6)
  have hr : 0 < r := Real.rpow_pos_of_pos hk' _
  have hr6 : r ^ 6 = (k:ℝ) := by
    simpa only [r, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow hk'.le (show (6:ℕ) ≠ 0 by norm_num)
  have hr10 : 10 ≤ r := le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) hr.le
    ((show (10:ℝ)^6 ≤ k by exact_mod_cast hk).trans_eq hr6.symm)
  have hε : 40 / r^2 ≤ 1 := (div_le_one (by positivity : 0 < r^2)).mpr
    (by nlinarith only [hr10])
  have hsmall : 12 * (1 / (k:ℝ) + 1 / (m:ℝ)) < (40 / r^2)^3 / 2048 := by
    have hmk : 1 / (m:ℝ) ≤ 1 / (k:ℝ) :=
      one_div_le_one_div_of_le hk' (Nat.cast_le.mpr hm)
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmk) (by norm_num : (0:ℝ) ≤ 12)).trans_lt ?_
    rw [← hr6]
    field_simp
    norm_num
  let N := ⌊r⌋₊
  have hN0 : 0 < N := Nat.floor_pos.mpr (by linarith only [hr10])
  have hN : (N:ℝ) ≤ r := Nat.floor_le hr.le
  have hlow : r ≤ 2 * (N:ℝ) := by
    have hlt : r < (N:ℝ) + 1 := Nat.lt_floor_add_one r
    linarith only [hlt, hr10]
  refine (hd k m hk0 (hk0.trans_le hm) _ (by positivity) hε hsmall N hN0).trans ?_
  have h₁ : 16 / (N:ℝ) ≤ 32 / r := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN0) hr]
    linarith only [hlow]
  have h₂ : 4 * (N:ℝ) * (40 / r^2) ≤ 168 / r := by
    field_simp
    linarith only [hN, hr]
  exact (add_le_add h₁ h₂).trans_eq (by rw [← add_div]; norm_num [r])

/-- A bound uniform over the second index survives the limit. -/
theorem power_rate_limit {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (nhds a))
    (hd : ∀ k m : ℕ, 10^6 ≤ k → k ≤ m → |f k - f m| ≤ 200 / (k:ℝ)^((1:ℝ) / 6)) :
    ∀ k : ℕ, 10^6 ≤ k → |f k - a| ≤ 200 / (k:ℝ)^((1:ℝ) / 6) :=
  fun k hk => le_of_tendsto (tendsto_const_nhds.sub hf).abs
    ((eventually_ge_atTop k).mono fun m hm => hd k m hk hm)

end K3
