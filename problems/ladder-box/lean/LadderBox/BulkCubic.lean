import LadderBox.Bulk

/-! # Cubic expansion of the integrated zero-support contribution -/

noncomputable section
namespace LadderBox

open MeasureTheory Filter Asymptotics
open scoped Topology

/-- On a two-sided real neighborhood the Gamma shapes are all positive,
including before multiplication by the singular factors from the gaps. -/
theorem sectorBulk_eq_G_near {n k : ℕ} (hk : k ≤ n) (L : ℝ) :
    ∀ᶠ q : ℝ in 𝓝 0, sectorBulk n k L q = (Sector.G n k L q : ℂ) :=
  have hs : ∀ᶠ q : ℝ in 𝓝 0, ∀ i, 0 < 1 + sectorShift n k i * q :=
    eventually_all.mpr fun i =>
      (show ContinuousAt (fun q => 1 + sectorShift n k i * q) (0 : ℝ) by
        fun_prop).tendsto.eventually_const_lt
        (show 0 < 1 + sectorShift n k i * 0 by simp)
  hs.mono fun q hq => by
    simp [sectorBulk, shiftedGamma_real_integral _ q hq,
      ← Sector.prod_gamma_eq_G hk (sectorShift n k) rfl (fun _ => rfl) L q]

open Sector in
/-- The actual holomorphic bulk integral, restricted to the real axis,
has the two-sided cubic expansion with a fourth-order error. -/
theorem sectorBulk_cubic {n k : ℕ} (hk : k ≤ n) (L : ℝ) :
    let B := 2 * (k : ℝ) - n
    let P : ℝ → ℝ := fun q : ℝ => 1 + q * B * L
      + q ^ 2 * ((2 * (k : ℝ)^2 + n/2) * zetaNat 2 + B^2 * L^2 / 2)
      + q ^ 3 * ((8 * (k : ℝ)^3 + n - 2*k) * zetaNat 3 / 3
         + B * (2 * (k : ℝ)^2 + n/2) * zetaNat 2 * L + B^3 * L^3 / 6)
    (fun q : ℝ => sectorBulk n k L q - (P q : ℂ)) =O[𝓝 0] (fun q => q ^ 4) := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (G_cubic hk L)
  exact (sectorBulk_eq_G_near hk L).mono fun x hx => by
    rw [hx, ← Complex.ofReal_sub, Complex.norm_real, one_mul]

end LadderBox
end
