module

public import MirrorPeriods.Moments.Jet
public import MirrorPeriods.Moments.Weights

/-!
# Evaluation on a geometric grid and absolute convergence of q-beta moments
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def sampled (p : ℕ → ℝ) (q : ℝ) (m : ℕ) := rescale (q^m) (mk p)

theorem sampled_conv (p r : ℕ → ℝ) (q : ℝ) (m : ℕ) :
    sampled (conv p r) q m = sampled p q m * sampled r q m := by
  rw [sampled, sampled, sampled, mk_conv, map_mul]

theorem coeff_sampled (p : ℕ → ℝ) (q : ℝ) (m n : ℕ) :
    coeff n (sampled p q m) = p n * (q^n)^m := by
  rw [sampled, coeff_rescale, coeff_mk, ← pow_mul, ← pow_mul, Nat.mul_comm, mul_comm]

theorem rescale_line (x y : ℝ) : rescale x (line y) = line (y*x) := by
  have he : rescale x (C y) = C y := by
    refine PowerSeries.ext fun n => ?_
    cases n
    all_goals simp [coeff_rescale, coeff_C]
  rw [line, line, map_sub, map_one, map_mul, he, rescale_X, map_mul, mul_assoc]

variable {q u : ℝ}

theorem Param.sample_equation (h : Param q u) (m : ℕ) :
    line (u*q^m) * sampled (weight q u) q m =
    line (q*q^m) * sampled (weight q u) q (m+1) := by
  simpa only [sampled, map_mul, rescale_line, rescale_rescale, pow_succ' q m] using
    congrArg (rescale (q^m)) h.equation

theorem Param.sample_bound (h : Param q u) (m n : ℕ) :
    0 < coeff n (sampled (weight q u) q m) ∧ coeff n (sampled (weight q u) q m) ≤ u^n := by
  rw [coeff_sampled]
  exact ⟨mul_pos (h.positive n) (pow_pos (pow_pos h.grid.pos _) _),
    (mul_le_of_le_one_right (h.positive n).le (pow_le_one₀ (pow_pos h.grid.pos _).le
      (pow_le_one₀ h.grid.pos.le h.grid.lt.le))).trans (h.bound n)⟩

theorem Param.jet_exists (h : Param q u) (m : ℕ) :
    ∃ a b, 0 < a ∧ Jet (sampled (weight q u) q m) a b := by
  have hs : Summable (fun n => coeff n (sampled (weight q u) q m)) :=
    Summable.of_nonneg_of_le (fun n => (h.sample_bound m n).1.le)
      (fun n => (h.sample_bound m n).2) (summable_geometric_of_lt_one h.param.pos.le h.param.lt)
  have ht : Summable (fun n : ℕ => u^n * (n:ℝ)) := by
    simpa only [pow_one, mul_comm] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖u‖ < 1 by simpa only [Real.norm_eq_abs, abs_of_pos h.param.pos] using h.param.lt)
  have hd : Summable (fun n => coeff n (θ (sampled (weight q u) q m))) := by
    simp only [coeff_θ]
    exact Summable.of_nonneg_of_le
      (fun n => mul_nonneg (h.sample_bound m n).1.le (Nat.cast_nonneg n))
      (fun n => mul_le_mul_of_nonneg_right (h.sample_bound m n).2 (Nat.cast_nonneg n)) ht
  exact ⟨_, _, hs.tsum_pos (fun n => (h.sample_bound m n).1.le) 0
    (h.sample_bound m 0).1, hs.hasSum, hd.hasSum⟩

end MirrorPeriods.Moments
