module

public import MirrorPeriods.SunsetExtra.TipPrimitive

/-!
# Local form of the descendant on the inverse branch
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset
variable {n j : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ}
  {z v : ℂ} {c : ℝ}

def normalizedLocal (n : ℕ) (A : ℕ → ℂ → ℂ) (j : ℕ) (v : ℂ) :=
  localSeries n A j (normalInverse n v)

def argument (n : ℕ) (v : ℂ) := sourceLog n 1 + Complex.log v

def AmbientLaw.localModel (h : AmbientLaw n B A L) (hn : 4 ≤ n) (j : ℕ) (v z : ℂ) :=
  twist (-argument n v)
    (fun i => h.regularLocal hn i z + localMode L i * argument n v) j

/-- Derivative of the regular model with respect to its second argument. -/
def leadingLocal (n : ℕ) (A : ℕ → ℂ → ℂ) (L : ℕ → ℝ) (j : ℕ) :=
  twist (-sourceLog n 1) (localSlope n A L) j

theorem argument_analytic (n : ℕ) : AnalyticAt ℂ (argument n) 1 := by
  exact analyticAt_const.add (log_slit_analytic Complex.one_mem_slitPlane)

theorem argument_one (n : ℕ) : argument n 1 = sourceLog n 1 := by
  rw [argument,Complex.log_one,add_zero]

theorem normalInverse_tendsto_wedge (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    Tendsto (normalInverse n) (𝓝[wedge c] 1) (𝓝[wedge (99/100)] 1) := by
  exact tendsto_nhdsWithin_iff.mpr ⟨normalInverse_tendsto hn hr,
    eventually_mem_nhdsWithin.mono (fun _ h => normalInverse_wedge hn hr h)⟩

theorem normalInverse_argument (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    ∀ᶠ v in 𝓝[wedge c] 1, logTarget n (normalInverse n v) = argument n v := by
  have hL := (log_slit_analytic Complex.one_mem_slitPlane).continuousAt.tendsto.comp
    (normalInverse_tendsto hn hr)
  have hH := (sourceLog_continuous hn 1 one_cap).tendsto.comp (normalInverse_tendsto_cap hn hr)
  let R := fun v => logTarget n (normalInverse n v) - sourceLog n 1
  have ht : Tendsto R (𝓝[wedge c] 1) (𝓝 0) := by
    simpa only [Complex.log_one,zero_add,sub_self] using! (hL.add hH).sub_const (sourceLog n 1)
  filter_upwards [self_mem_nhdsWithin,(normalInverse_tendsto hn hr).eventually_ne one_ne_zero,
    ht.eventually (Metric.ball_mem_nhds _ Real.pi_pos)] with v hv hne h
  have he : Complex.exp (R v) = v := by
    rw [show R v = Complex.log (normalInverse n v) +
        (sourceLog n (normalInverse n v) - sourceLog n 1) by unfold R logTarget; ring,
      Complex.exp_add,Complex.exp_log hne,← normal_formula hn,normal_normalInverse hn hr hv]
  rw [dist_zero_right] at h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)
  have hd := Complex.log_exp h₁ h₂.le
  rw [he] at hd
  unfold argument; rw [hd]; unfold R; ring

theorem AmbientLaw.normalized_analytic (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hr : WedgeRegular n c) (hj : j ≤ n) :
    AnalyticOnNhd ℂ (normalizedLocal n A j) (wedge c) := by
  intro v hv
  exact (h.localSeries_analytic hn hj _ (wedge_sourceDomain (normalInverse_wedge hn hr hv))).comp
    (normalInverse_analytic hn hr v hv)

theorem AmbientLaw.normalized_formula (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hr : WedgeRegular n c) (hj : j ≤ n) :
    ∀ᶠ v in 𝓝[wedge c] (1:ℂ), normalizedLocal n A j v =
      h.localModel hn j v (normalInverse n v) := by
  have he : ∀ᶠ v in 𝓝[wedge c] (1:ℂ), ∀ i ∈ range (j+1),
      frobeniusLocal A (j-i) (normalInverse n v) = h.regularLocal hn (j-i) (normalInverse n v) +
        localMode L (j-i) * logTarget n (normalInverse n v) := by
    rw [eventually_all_finset]
    intro i _
    exact (normalInverse_tendsto_wedge hn hr).eventually
      (h.regularLocal_spec hn ((Nat.sub_le j i).trans hj)).2.2
  filter_upwards [he,normalInverse_argument hn hr] with v hev hv
  rw [normalizedLocal,localSeries_logTarget,localModel,hv]
  unfold twist
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [hev i hi,hv]

theorem AmbientLaw.model_analytic (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hj : j ≤ n) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) (hg' : g 1 = 1) :
    AnalyticAt ℂ (fun v => h.localModel hn j v (g v)) 1 := by
  apply twist_analytic (a := fun i v => h.regularLocal hn i (g v) + localMode L i * argument n v)
    (argument_analytic n).neg
  intro i hi
  have hf : AnalyticAt ℂ (h.regularLocal hn i) (g 1) := by
    rw [hg']; exact (h.regularLocal_spec hn (hi.trans hj)).1
  exact (hf.comp hg).add (analyticAt_const.mul (argument_analytic n))

theorem AmbientLaw.model_deriv (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hj : j ≤ n) :
    HasDerivAt (h.localModel hn j 1) (leadingLocal n A L j) 1 := by
  unfold localModel leadingLocal twist
  rw [argument_one]
  refine HasDerivAt.fun_sum fun i _ => ?_
  obtain ⟨ha,hd,_⟩ := h.regularLocal_spec hn ((Nat.sub_le j i).trans hj)
  rw [← hd]
  exact (ha.differentiableAt.hasDerivAt.add_const _).const_mul _

end MirrorPeriods.Sunset
