/- Model ID: GPT-6 (exact ID unavailable) -/
import Obstruction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Filter Topology
namespace BKN.Five

private theorem zeroCoeff (c : ℕ → ℂ)
    (h : ∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun n => c n * z^n) 0) : c 0 = 0 :=
  let hn : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := eventually_mem_nhdsWithin
  let ⟨w, hw, hne⟩ := (h.and hn).exists
  let ht : Tendsto (fun z : ℂ => z) (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  let bound : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < ‖w‖ :=
    ht.norm.eventually (eventually_lt_nhds ((norm_zero (E:=ℂ)).trans_lt (norm_pos_iff.mpr hne)))
  let hlim := tendsto_tsum_of_dominated_convergence
    (f:=fun (z : ℂ) (n:ℕ) => c n * z^n)
    (g:=fun n => c n * (0:ℂ)^n)
    hw.summable.norm
    (fun n => (ht.pow n).const_mul (c n))
    (bound.mono fun z hz n => by
      simpa only [norm_mul, norm_pow] using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg z) hz.le n) (norm_nonneg (c n)))
  let hval := tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds (h.mono fun _ hz => hz.tsum_eq)
  let h0 : (∑' n, c n * (0:ℂ)^n) = c 0 * 0^0 := tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])
  by simpa using h0.symm.trans hval

private theorem dropFirst (c : ℕ → ℂ)
    (h : ∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun n => c n * z^n) 0) (h0 : c 0 = 0) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun n => c (n+1) * z^n) 0 :=
  let hn : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := eventually_mem_nhdsWithin
  (h.and hn).mono fun z ⟨hz,hne⟩ =>
    let htail : HasSum (fun n => c (n + 1) * z^(n+1)) 0 :=
      (hasSum_nat_add_iff (f:=fun n => c n*z^n) 1).mpr (by simpa [h0] using hz)
    by simpa only [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hne, zero_div] using htail.div_const z

theorem uniqueZero (c : ℕ → ℂ) (h : ∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun n => c n * z^n) 0) : ∀ n, c n = 0 :=
  fun n => Nat.rec (motive := fun j => ∀ d : ℕ → ℂ,
      (∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun i => d i * z^i) 0) → d j = 0)
    (fun d hd => zeroCoeff d hd)
    (fun _ ih d hd => ih (fun i => d (i+1)) (dropFirst d hd (zeroCoeff d hd)))
    n c h
end BKN.Five
