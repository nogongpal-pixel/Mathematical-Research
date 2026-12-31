module

public import MirrorPeriods.SunsetExtra.Obstruction

/-!
# The branch point of the inverse mirror coordinate
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ}

/-- The input disk below the logarithmic threshold. -/
def inner (n : ℕ) : Set ℂ := Metric.ball 0 (mass n)⁻¹

/-- Continuation through a point from the interior of a disk. -/
def ExtendsAcross (f : ℂ → ℂ) (r : ℝ) (w : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ g =ᶠ[𝓝[Metric.ball 0 r] w] f

theorem mem_inner {y : ℂ} : y ∈ inner n ↔ ‖y‖ < (mass n)⁻¹ := by
  simp [inner,Metric.mem_ball]

theorem inner_subset_shield (hn : 4 ≤ n) : inner n ⊆ shield n := by
  intro y hy
  have h := mem_inner.mp hy
  exact interior_subset (shield_interior hn (slit_of_norm hn h) (mirror_norm_lt hn h).le)

theorem threshold_cluster (hn : 4 ≤ n) : (𝓝[inner n] (threshold n)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,inner,closure_ball _ (inv_pos.mpr (mass_pos hn)).ne',
    Metric.mem_closedBall,dist_zero_right,threshold_norm hn]

theorem mirror_tendsto (hn : 4 ≤ n) :
    Tendsto (mirror n) (𝓝[inner n] (threshold n)) (𝓝 (-(rho n:ℂ))) := by
  rw [← mirror_threshold hn]
  exact ((mirror_continuousOn hn _ (threshold_shield hn)).mono (inner_subset_shield hn)).tendsto

theorem mirror_maps_inner (hn : 4 ≤ n) :
    Tendsto (mirror n) (𝓝[inner n] (threshold n)) (𝓝[Metric.ball 0 (rho n)] (-(rho n:ℂ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨mirror_tendsto hn,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [Metric.mem_ball,dist_zero_right] using mirror_norm_lt hn (mem_inner.mp hy)

theorem mirror_no_extension (hn : 4 ≤ n) :
    ¬ ExtendsAcross (mirror n) (mass n)⁻¹ (threshold n) := by
  rintro ⟨g,hg,he⟩
  have := threshold_cluster hn
  have hval := tendsto_nhds_unique
    (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := inner n)))
    ((mirror_tendsto hn).congr' he.symm)
  have hne : g (threshold n) ≠ 0 := by
    rw [hval,neg_ne_zero,Complex.ofReal_ne_zero]; exact (rho_pos n).ne'
  have ha := (analyticAt_id.mul hg.deriv).div hg hne
  apply Stieltjes_no_extension hn ha
  simp_rw [← mem_inner]
  rw [← eventually_nhdsWithin_iff]
  filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr he,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hne)] with y hy he' hne'
  rw [(show IsOpen (inner n) from Metric.isOpen_ball).nhdsWithin_eq hy] at he'
  have heq : g =ᶠ[𝓝 y] mirror n := he'
  have hval' : g y = mirror n y := he'.self_of_nhds
  simp only [Pi.div_apply, Pi.mul_apply,id_eq,hval',heq.deriv_eq,
    (mirror_deriv hn (slit_of_norm hn (mem_inner.mp hy))).deriv]
  rw [div_eq_iff (hval' ▸ hne' : mirror n y ≠ 0),mirror]
  ring

private theorem extension_deriv_ne (hn : 4 ≤ n) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g (-(rho n:ℂ)))
    (hcomp : (g ∘ mirror n) =ᶠ[𝓝[inner n] (threshold n)] id) :
    deriv g (-(rho n:ℂ)) ≠ 0 := by
  let D := fun y => Complex.exp (-logAverage n y) * Stieltjes n y
  have hd : D (threshold n) ≠ 0 := by
    apply mul_ne_zero (Complex.exp_ne_zero _)
    rw [Stieltjes_threshold hn,Complex.ofReal_ne_zero]
    exact (zero_lt_one.trans_le (reciprocal_ge hn)).ne'
  have hlim : Tendsto (fun y => (D y)⁻¹) (𝓝[inner n] (threshold n)) (𝓝 (D (threshold n))⁻¹) :=
    (((mirrorSlope_continuousOn hn _ (threshold_shield hn)).mono
      (inner_subset_shield hn)).inv₀ hd).tendsto
  have : (𝓝[inner n] (threshold n)).NeBot := threshold_cluster hn
  suffices he : deriv g (-(rho n:ℂ)) = (D (threshold n))⁻¹ by
    exact he ▸ inv_ne_zero hd
  apply tendsto_nhds_unique (hg.deriv.continuousAt.tendsto.comp (mirror_tendsto hn))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr hcomp] with y hy he
  rw [(show IsOpen (inner n) from Metric.isOpen_ball).nhdsWithin_eq hy] at he
  have hs := slit_of_norm hn (mem_inner.mp hy)
  have hne : D y ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Stieltjes_ne hn hs)
  exact ((mirror_strictDeriv hn hs).to_local_left_inverse hne
    (g := g) he).hasDerivAt.deriv.symm

/-- The inverse has no continuation at the negative endpoint. -/
theorem mirrorInverse_no_extension (hn : 4 ≤ n) :
    ¬ ExtendsAcross (mirrorInverse n) (rho n) (-(rho n:ℂ)) := by
  rintro ⟨g,hg,he⟩
  have hcomp : (g ∘ mirror n) =ᶠ[𝓝[inner n] (threshold n)] id := by
    filter_upwards [(mirror_maps_inner hn).eventually he,self_mem_nhdsWithin] with y hy hy'
    exact hy.trans (mirrorInverse_mirror_of_norm hn (mem_inner.mp hy'))
  have := threshold_cluster hn
  have hval : g (-(rho n:ℂ)) = threshold n := tendsto_nhds_unique
    (hg.continuousAt.tendsto.comp (mirror_tendsto hn))
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' hcomp.symm)
  have hne := extension_deriv_ne hn hg hcomp
  have ha := hg.analyticAt_localInverse hne
  rw [hval] at ha
  apply mirror_no_extension hn
  refine ⟨_,ha,?_⟩
  filter_upwards [hcomp,(mirror_tendsto hn).eventually
    (hg.hasStrictDerivAt.eventually_left_inverse hne)] with y hy hy'
  exact (congrArg _ hy.symm).trans hy'

/-- The unique dominant singularity on the circle. -/
theorem mirrorInverse_singular_iff (hn : 4 ≤ n) {w : ℂ} (hw : ‖w‖ = rho n) :
    ¬ ExtendsAcross (mirrorInverse n) (rho n) w ↔ w = -(rho n:ℂ) := by
  refine ⟨?_,fun h => h ▸ mirrorInverse_no_extension hn⟩
  intro h
  by_contra h'
  exact h ⟨mirrorInverse n,mirrorInverse_analytic hn ⟨hw.le,h'⟩,EventuallyEq.rfl⟩

end MirrorPeriods.Sunset
