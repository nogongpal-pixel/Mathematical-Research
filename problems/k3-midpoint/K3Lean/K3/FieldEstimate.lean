import K3.MonotoneStrip
import Mathlib.Analysis.Complex.RealDeriv

/-! Restriction of a regular complex remainder to the positive axis. -/
open Set Filter
open scoped Topology
noncomputable section
namespace K3.Partial

theorem real_error {G : ℂ → ℂ} (hd : DifferentiableAt ℂ G 0) (hz : (G 0).re = 0)
    (he : ∀ᶠ u : ℝ in 𝓝[>] 0,
      (G u).re = normal u 0 - (-(2/Real.pi) * u * Real.log u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      |normal u 0 - (-(2/Real.pi) * u * Real.log u)| ≤ C * u := by
  obtain ⟨C,hC,h⟩ := hd.isBigO_sub.exists_nonneg
  have ht : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,he,ht.eventually h.bound] with u hu h₁ h₂
  rw [← h₁]
  have hm := (Complex.abs_re_le_norm (G u - G 0)).trans h₂
  rwa [Complex.sub_re,hz,sub_zero,sub_zero,Complex.norm_of_nonneg hu.le] at hm

theorem axis_continuous :
    ContinuousWithinAt (fun u => W u 0) (Ici 0) 0 :=
  (W_boundary band_zero).continuousWithinAt

theorem axis_derivative :
    ∀ᶠ u in 𝓝[>] (0:ℝ), HasDerivAt (fun t => W t 0) (normal u 0) u := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with u hu
  exact W_u hu band_zero

theorem axis_identity {u : ℝ} (hu : u ∈ I) :
    2 * W u 0 = Convergence.limitPotential (Chart.x u 0) + u := by
  rw [W,inv_zero hu,Chart.F]
  ring

end K3.Partial
