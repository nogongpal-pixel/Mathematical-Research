import Jha.Defs
import Mathlib.Analysis.PSeries

open Filter Topology

namespace Jha

/-- Absolute summability of the rows and their sums lets us telescope the
Wilf–Zeilberger relation in both indices. -/
theorem telescope (f g : ℕ → ℕ → ℂ) (v : ℂ)
    (wz : ∀ n k, g n (k + 1) - g n k = f (n + 1) k - f n k)
    (g_top : ∀ n, Tendsto (g n) atTop (𝓝 0))
    (first : HasSum (f 0) v)
    (bound : ∀ n k, ‖f n k‖ ≤
      256 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n * (1 / ((k : ℝ) + 1) ^ 3)) :
    HasSum (fun n => g n 0) v := by
  have hs : Summable (fun p : ℕ × ℕ => f p.1 p.2) := by
    have hn : Summable (fun n : ℕ => 256 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) := by
      simpa only [pow_one, ← add_one_mul, ← mul_assoc] using
        ((summable_pow_mul_geometric_of_norm_lt_one 1
          (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).add
          (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))).mul_left 256
    have hk : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
    exact Summable.of_norm_bounded
      (hn.mul_of_nonneg hk (fun n => by positivity) (fun k => by positivity))
      (fun p => bound p.1 p.2)
  let s (n : ℕ) := ∑' k, f n k
  have hrow (n : ℕ) : HasSum (f n) (s n) := (hs.prod_factor n).hasSum
  have ht : Summable s := hs.prod
  -- Subtracting the shifted series of row sums leaves the first row.
  have hd : HasSum (fun n => s n - s (n + 1)) v := by
    have heq : (∑' n, s n) - (∑' n, s (n + 1)) = v := by
      rw [ht.tsum_eq_zero_add, add_sub_cancel_right, (hrow 0).unique first]
    exact heq ▸ ht.hasSum.sub ((summable_nat_add_iff 1).mpr ht).hasSum
  -- The partial row differences telescope in k, with vanishing upper boundary.
  refine hd.congr_fun fun n => ?_
  have hlim := ((hrow (n + 1)).sub (hrow n)).tendsto_sum_nat
  simp only [← wz, Finset.sum_range_sub] at hlim
  simpa using congrArg Neg.neg
    (tendsto_nhds_unique ((g_top n).sub (tendsto_const_nhds (x := g n 0))) hlim)
end Jha
