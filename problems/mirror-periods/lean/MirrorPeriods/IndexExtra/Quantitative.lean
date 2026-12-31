module

public import MirrorPeriods.IndexExtra.DefectPower
public import MirrorPeriods.Index.IndexLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# The quantitative seven-eighths bound for the logarithmic index defect
-/

@[expose] public section
namespace MirrorPeriods.Index

open Real Filter Asymptotics

variable {n : ℕ}

theorem log_base_le (n : ℕ) : log (base n:ℝ) ≤ 2^n := by
  have hb : (0:ℝ) < base n := by exact_mod_cast (show 0 < base n from base_one n)
  have h := log_le_log hb (show (base n:ℝ) ≤ 2^(2^n) by exact_mod_cast syl_bound n)
  rw [log_pow] at h
  push_cast at h
  apply h.trans
  apply mul_le_of_le_one_right (by positivity)
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem log_mPrime_nonneg (hn : 2 ≤ n) : 0 ≤ log (mPrime n:ℝ) := by
  apply log_nonneg
  exact_mod_cast (show 1 ≤ mPrime n from (defect_bound n hn).1)

theorem log_mPrime_upper (hn : 140 ≤ n) :
    log (mPrime n:ℝ) ≤ 2^20 * ((2:ℝ)^(block n))^8 := by
  apply (log_bounds (n:=n) (by omega)).2.trans
  have ht := (log_base_le n).trans (pow_le_pow_right₀ (by norm_num) (block_bounds hn).2.1)
  rw [pow_add, mul_comm 8 (block n), pow_mul] at ht
  have h1 : 1 ≤ ((2:ℝ)^(block n))^8 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [ht, h1, log_le_sub_one_of_pos (show (0:ℝ) < 21 by norm_num)]

theorem log_defect_scaled (hn : 140 ≤ n) :
    2^(block n) * log (defect n:ℝ) ≤ 8 * log (mPrime n:ℝ) := by
  have hd : (0:ℝ) < defect n := zero_lt_one.trans_le (defect_one (by omega))
  have hu := log_le_log (pow_pos hd (2^(block n)))
    (show (defect n:ℝ)^(2^(block n)) ≤ (mPrime n:ℝ)^8 by exact_mod_cast defect_power hn)
  rw [log_pow, log_pow] at hu
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hu

theorem scale_inequality {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (hm : y ≤ 2^20 * z^8) (hd : z*x ≤ 8*y) :
    x ≤ 64*y^((7:ℝ)/8) := by
  apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow, ← rpow_mul_natCast hy, show (7:ℝ)/8 * ((8:ℕ):ℝ) = ((7:ℕ):ℝ) by norm_num,
    rpow_natCast]
  apply le_of_mul_le_mul_left _ (pow_pos hz 8)
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg hz.le hx) hd 8).trans
  rw [mul_pow]
  have h1 := mul_le_mul_of_nonneg_right hm (pow_nonneg hy 7)
  linarith only [h1, mul_nonneg (pow_nonneg hz.le 8) (pow_nonneg hy 7)]

/-- Explicit numerical form of the asymptotic defect estimate. -/
theorem seven_eighths_bound (hn : 140 ≤ n) :
    log (defect n:ℝ) ≤ 64 * (log (mPrime n:ℝ))^((7:ℝ)/8) :=
  scale_inequality (log_nonneg (defect_one (by omega))) (log_mPrime_nonneg (by omega))
    (by positivity) (log_mPrime_upper hn) (log_defect_scaled hn)

/-- Quantitative loss in the true quotient order. -/
theorem seven_eighths :
    (fun n : ℕ => log (defect n:ℝ)) =O[atTop]
      (fun n => (log (mPrime n:ℝ))^((7:ℝ)/8)) := by
  refine isBigO_iff.mpr ⟨64, ?_⟩
  filter_upwards [eventually_ge_atTop 140] with n hn
  have hh := log_nonneg (defect_one (n := n) (by omega))
  have hm := log_mPrime_nonneg (n := n) (by omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg hh, abs_of_nonneg (rpow_nonneg hm _)]
  exact seven_eighths_bound hn

theorem growth_real (hn : 2 ≤ n) :
    (mPrime n:ℝ)^((5:ℝ)/8) / (constant n:ℝ) ≤ (index n:ℝ) := by
  have hc : (0:ℝ) < constant n := by unfold constant; split <;> norm_num
  have hi : (0:ℝ) < index n := by exact_mod_cast index_pos hn
  have hm : (0:ℝ) < mPrime n := by exact_mod_cast (defect_bound n hn).1
  rw [div_le_iff₀ hc, mul_comm]
  apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) (by positivity)
  rw [← rpow_mul_natCast hm.le, show (5:ℝ)/8 * ((8:ℕ):ℝ) = ((5:ℕ):ℝ) by norm_num,
    rpow_natCast]
  exact_mod_cast growth n hn

open Polynomial Finset

def mass (p : ℤ[X]) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem Envelope.mass_le {p : ℤ[X]} {h : ℤ} (hp : Envelope p h) : mass p ≤ h := by
  obtain ⟨q,hq,he⟩ := hp
  have h0 (i : ℕ) := (abs_nonneg _).trans (hq i)
  have hs : p.support ⊆ q.support := by
    intro i hi
    apply mem_support_iff.mpr
    exact ((abs_pos.mpr (mem_support_iff.mp hi)).trans_le (hq i)).ne'
  apply le_trans _ he
  rw [eval_eq_sum]
  simp only [Polynomial.sum, one_pow, mul_one, mass]
  apply le_trans (sum_le_sum (fun i _ => hq i))
  exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => h0 i)

theorem Tiny.log_mass {p : ℤ[X]} (hp : Tiny p n) :
    Real.log (1 + (mass p:ℝ)) ≤ n + 1 := by
  have hn : (0:ℝ) ≤ mass p := by
    exact_mod_cast (show 0 ≤ mass p from sum_nonneg (fun _ _ => abs_nonneg _))
  have hu : (mass p:ℝ) ≤ 2^n := by exact_mod_cast Envelope.mass_le hp
  have hu' : 1+(mass p:ℝ) ≤ 2^(n+1) := by
    rw [pow_succ]
    linarith [show 1 ≤ (2:ℝ)^n from one_le_pow₀ (by norm_num)]
  apply (log_le_log (by positivity) hu').trans
  rw [log_pow]
  push_cast
  apply mul_le_of_le_one_right (by positivity)
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

/-- Uniform logarithmic coefficient-sum bound for all four backward polynomials. -/
theorem fraction_log_mass {c : ℤ} {e : ℕ} (hc : |c| ≤ 8) (he : e ≤ 2) (i : ℕ)
    {p : ℤ[X]} (hp : p ∈ [(fraction c e i).p, (fraction c e i).t,
      (fraction c e i).g, (fraction c e i).den]) :
    log (1 + (mass p:ℝ)) ≤ 16*((i:ℝ)+1)*2^i+1 := by
  have hs := fraction_small hc he i
  have ht : Tiny p (16*(i+1)*2^i) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> first | exact hs.p | exact hs.t | exact hs.g | exact hs.den
  simpa using ht.log_mass

theorem log_rho_scale {e : ℕ} (he : 1 ≤ e) (he' : e ≤ 2) (R : ℕ) :
    (2:ℝ)^R * log 2 ≤ log (rho e R:ℝ) ∧ log (rho e R:ℝ) ≤ 3*2^R * log 2 := by
  have hl : (2:ℝ)^(2^R) ≤ rho e R := by exact_mod_cast rho_lower he R
  have hu : (rho e R:ℝ) ≤ 2^(3*2^R) := by exact_mod_cast rho_upper he' R
  have hp : (0:ℝ) < (2:ℝ)^(2^R) := by positivity
  have hb := log_le_log hp hl
  have ht := log_le_log (hp.trans_le hl) hu
  rw [log_pow] at hb ht
  simpa using And.intro hb ht

end MirrorPeriods.Index
