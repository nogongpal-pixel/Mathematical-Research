import K3.Activate
import K3.Canonical
import K3.Strict
import K3.AngleFlow
import K3.Packing

/-! The finite comparison on the sample grids. Graph construction, stability,
centering and the passage to the limit are internal. The two estimates still
to verify concern only the comparison cells, not the exact equal-area weights. -/
open Posture Filter
noncomputable section
namespace K3
open Anchored Average Energy Convergence

/-- A normalized symmetric comparison with all sites active. -/
structure Trial (r : ℕ) where
  v : SiteR r → ℝ
  symm : Site.IsSymmetric v
  cells : ∀ a, (cell v a).Nonempty
  tip : v (mid (sample r)) = limitWeight + amplitude r
  base : v (center r) = 0

namespace Trial

variable {r : ℕ} {A C : ℝ}

def profile (t : Trial r) := ofWeights t.v t.symm t.tip t.base

theorem profile_eq (t : Trial r) : t.profile.v = t.v :=
  ofWeights_v _ _ _ _

def G (t : Trial r) := Canonical.graph t.v
def lab (t : Trial r) : Fin t.G.n ≃ SiteR r := Canonical.label t.v
def x (t : Trial r) := t.lab.symm (mid (sample r))
def z (t : Trial r) := t.lab.symm (center r)

def imbalance (t : Trial r) (i : Fin t.G.n) :=
  2 * (μ.real (cell t.v (t.lab i)) - 1 / (2 * scale (sample r)^2 + 2))

theorem residual_eq (t : Trial r) :
    (fun i => residual t.profile.v (t.lab i)) = t.imbalance := by
  funext i
  rw [profile_eq, residual, weight_volume]
  rfl

/-- Stability on the graph defined by the trial itself. -/
theorem stable (t : Trial r) :
    t.G.energy (difference t.v t.lab) ≤ 2 * pairingLoss t.v := by
  rw [← Flow.pairing_eq t.v t.lab]
  exact Canonical.stable t.symm t.cells

theorem exists_near :
    ∀ᶠ r in atTop, ∃ t : Trial r, ∀ a,
      limitPotential (coord a) + amplitude r ≤ t.v a ∧ t.v a ≤ limitPotential (coord a) := by
  have hw : -limitWeight < 0 := neg_neg_of_pos limitWeight_pos
  filter_upwards [amplitude_tendsto.eventually (le_mem_nhds hw)] with r hr
  obtain ⟨hs, ha, hb, hm, hc⟩ :=
    Activation.example_spec (r := r) (show 0 ≤ limitWeight + amplitude r by linarith only [hr])
  exact ⟨⟨Activation.exampleWeights r, hs, ha, hm, hb⟩, hc⟩

/-- No prescribed rates. -/
theorem exists_stable :
    ∀ᶠ r in atTop, ∃ t : Trial r,
      t.G.energy (difference t.v t.lab) ≤ 2 * pairingLoss t.v ∧
      ∀ a, |t.v a - limitPotential (coord a)| ≤ |amplitude r| := by
  filter_upwards [exists_near] with r hr
  obtain ⟨t,ht⟩ := hr
  refine ⟨t, t.stable, fun a => ?_⟩
  rw [abs_of_neg (amplitude_neg r), abs_le]
  constructor <;> linarith only [(ht a).1, (ht a).2, amplitude_neg r]

structure Bounds (t : Trial r) (C : ℝ) where
  correct : ApproxFlow t.G (mesh (sample r)) t.imbalance (C * mesh (sample r)^2)
  source : ApproxFlow t.G (mesh (sample r)) (dipole t.x t.z) (C * rootLog (sample r))

def Bounds.toTests {t : Trial r} (B : t.Bounds C) : Flow.Tests r C where
  p := t.profile
  g := t.G
  label := t.lab
  correct := by rw [t.residual_eq]; exact B.correct
  source := B.source

theorem Bounds.energy {t : Trial r} (B : t.Bounds C) :
    B.toTests.g.energy (difference B.toTests.p.v B.toTests.label) ≤
      2 * pairingLoss B.toTests.p.v := by
  change t.G.energy (difference t.profile.v t.lab) ≤ 2 * pairingLoss t.profile.v
  rw [t.profile_eq]
  exact t.stable

theorem error {t : Trial r} (B : t.Bounds C) (hc : 0 ≤ C)
    (hsmall : 164*(C * mesh (sample r)^2) ≤ 1) :
    |atMid (sample r) - limitWeight - amplitude r| ≤
    (48544*C^2) * mesh (sample r)^2 * rootLog (sample r) := by
  have h := B.toTests.error hc hsmall B.energy
  have he : amplitude r = 2 * closedKernel (mesh (sample r)) :=
    congrArg (2 * ·) (Green.value_eq (inv_pos.mpr (scale_pos _)))
  rw [he, abs_le]
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

end Trial

def FlowBounds : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in atTop, ∃ t : Trial r, Nonempty (t.Bounds C)

theorem problem_one_of_flow_bounds (H : FlowBounds) : ProblemOne := by
  obtain ⟨C,hc,h⟩ := H
  apply Flow.via_tests hc
  filter_upwards [h] with r hr
  obtain ⟨t,⟨B⟩⟩ := hr
  exact ⟨B.toTests,B.energy⟩

namespace Trial
variable {r : ℕ} {A : ℝ}

/-- Local alternative to the two global estimates. The correction has a
pointwise balance test and edgewise size tests. Both unit sources are
constructed from the walks. -/
structure Patches (g : Energy.Graph) (x z : Fin g.n) (F : Fin g.n → ℝ) (h L A : ℝ) where
  corr : Fin g.m → ℝ
  area : ∀ i, |F i - g.div corr i| ≤ A * h^4
  packing : Packing g corr h A (residualRate h)
  tipBox : Angle.Boxes g x h A
  baseBox : Angle.Boxes g z h A
  tipCover : Angle.Boxes.Cover tipBox
  baseCover : Angle.Boxes.Cover baseBox
  tipCount : (tipCover.n:ℝ) ≤ A * L^2
  baseCount : (baseCover.n:ℝ) ≤ A * L^2

abbrev Local (t : Trial r) (A : ℝ) :=
  Patches t.G t.x t.z t.imbalance (mesh (sample r)) (rootLog (sample r)) A

def Local.bounds {t : Trial r} (D : t.Local A) (ha : 1 ≤ A)
    (hs : A * mesh (sample r) ≤ 1/2) (hl : 1 ≤ rootLog (sample r)) :
    t.Bounds (4*A^2) where
  correct := {
    q := D.corr
    defect := fun i => (D.area i).trans (by
      have hu : A ≤ 4 * A^2 := by nlinarith only [ha]
      exact (mul_le_mul_of_nonneg_right hu (show 0 ≤ mesh (sample r)^4 by positivity)).trans_eq
        (by ring))
    cost := D.packing.dissipation (by nlinarith only [show 0 ≤ A^4 by positivity]) }
  source := Angle.box_source D.tipCover D.baseCover (inv_pos.mpr (scale_pos _))
    (zero_le_one.trans ha) hs hl D.tipCount D.baseCount le_rfl

end Trial

def LocalBounds : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ r in atTop, ∃ t : Trial r, Nonempty (t.Local A)

theorem LocalBounds.flows (H : LocalBounds) : FlowBounds := by
  obtain ⟨A,ha,h⟩ := H
  refine ⟨4*A^2,by positivity,?_⟩
  have ht : Tendsto (fun r => mesh (sample r)) atTop (nhds 0) :=
    (scale_tendsto.comp sample_tendsto).inv_tendsto_atTop
  have hs := (tendsto_const_nhds (x := A)).mul ht
  rw [mul_zero] at hs
  have hl : Tendsto rootLog atTop atTop := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp scale_tendsto)
  filter_upwards [h, hs.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (hl.comp sample_tendsto).eventually (eventually_ge_atTop 1)] with r hr hsr hlr
  obtain ⟨t,⟨D⟩⟩ := hr
  exact ⟨t,⟨D.bounds ha hsr hlr⟩⟩

theorem problem_one_of_local_bounds (H : LocalBounds) : ProblemOne :=
  problem_one_of_flow_bounds H.flows

end K3
