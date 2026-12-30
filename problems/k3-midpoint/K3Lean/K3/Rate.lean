import K3.Convergence
import K3.Order
import K3.Ball

/-! An explicit error bound for the entire grid, independent of the geometric bridge. -/
open Filter MeasureTheory
noncomputable section
namespace K3
open Convergence

theorem pair_bound (x : Ambient) :
    ∀ k m : ℕ, 10^6 ≤ k → k ≤ m →
    |V k x - V m x| ≤ 200 / (k:ℝ)^((1:ℝ)/6) := by
  apply power_rate (d := fun k m => |V k x - V m x|)
  intro k m hk hm ε he he1 hi N hN
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hg := uniform_of_cubic_integral he he1 (gap k m) (gap_cont k m)
    (gap_nonneg k m) (gap_abs k m) ((gap_integral_bound k m).trans_lt hi)
  exact V_cross_abs k m (common_support_oscillation (gap_supports k m hg) hN) x

theorem potential_bound (x : Ambient) (k : ℕ) (hk : 10^6 ≤ k) :
    |V k x - limitPotential x| ≤ 200 / (k:ℝ)^((1:ℝ)/6) :=
  power_rate_limit (V_tendsto x) (pair_bound x) k hk

theorem weight_bound (k : ℕ) (hk : 10^6 ≤ k) (α : Point k) :
    |weight α - limitPotential (coord α)| ≤ 200 / (k:ℝ)^((1:ℝ)/6) := by
  have : NeZero k := ⟨by omega⟩
  rw [← V_grid α]
  exact potential_bound _ _ hk

theorem midpoint_bound (n : ℕ) (hn : 10^6 ≤ degree n) :
    |atMid n - limitWeight| ≤ 200 / (scale n)^((1:ℝ)/6) := by
  rw [atMid_eq, identify]
  exact potential_bound _ _ hn

theorem sample_bound (r : ℕ) (hr : 10^6 ≤ 6 * 2^r) :
    |atMid (sample r) - limitWeight| ≤ 200 / (6 * (2:ℝ)^r)^((1:ℝ)/6) := by
  rw [← scale_sample r]
  exact midpoint_bound _ ((degree_sample r).symm ▸ hr)

end K3
