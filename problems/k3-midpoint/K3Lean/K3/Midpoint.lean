import K3.Model
import K3.Green
import K3.Packing

/-! The reduction uses the actual uniform Laguerre cells on the tetrahedron.
The existence of the family of comparison diagrams is a separate open obligation. -/
open Filter
noncomputable section
namespace K3

def mesh (n : ℕ) := (scale n)⁻¹
def rootLog (n : ℕ) := Real.sqrt (Real.log (scale n))

def difference {k t : ℕ} (v : Point k → ℝ) (label : Fin t ≃ Point k) (i : Fin t) : ℝ :=
  (weight (label i) - v (label i)) / 2

/-- Data for a single scale. The comparison v is in the original units,
i.e. twice the comparison potential of Sections 2-10 of the manuscript. -/
structure Diagram (a C : ℝ) (n : ℕ) where
  graph : Energy.Graph
  label : Fin graph.n ≃ Point (degree n)
  v : Point (degree n) → ℝ
  ties : NoTies v
  value : v (mid n) = a + 2 * Green.value (mesh n)
  b : Fin graph.n
  balanced : (label b).IsMostBalanced
  anchor : |v (label b) / 2| ≤ C * mesh n ^ 2
  mean : ℝ
  poincare : mesh n ^ 2 * (∑ i, |difference v label i - mean|) ≤
    C * Real.sqrt (graph.energy (difference v label))
  geometry : Energy.Refinement graph (difference v label) (fun i => residual v (label i))
  corr : Fin graph.m → ℝ
  rem : Fin graph.n → ℝ
  split : ∀ i, residual v (label i) = graph.div corr i + rem i
  small : ∀ i, |rem i| ≤ C * mesh n ^ 4
  dissipation : graph.cost corr ≤ (C * mesh n ^ 2)^2
  sourceM : Energy.Probe graph (label.symm (mid n)) (mesh n) (rootLog n) C
  sourceB : Energy.Probe graph b (mesh n) (rootLog n) C

/-- This proposition is not postulated as an axiom. It is an explicit premise. -/
def GeometricInput (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, Nonempty (Diagram a C n)

theorem Diagram.at_anchor {a C : ℝ} {n : ℕ} (D : Diagram a C n) :
    |difference D.v D.label D.b| ≤ C * mesh n ^ 2 := by
  rw [difference, weight_zero.mpr D.balanced, zero_sub, neg_div, abs_neg]
  exact D.anchor

theorem Diagram.at_mid {a C : ℝ} {n : ℕ} (D : Diagram a C n) :
    difference D.v D.label (D.label.symm (mid n)) =
      (atMid n - a) / 2 - closedKernel (mesh n) := by
  rw [difference, Equiv.apply_symm_apply, D.value, atMid, mesh,
    Green.value_eq (inv_pos.mpr (scale_pos n))]
  unfold closedKernel
  ring

def Diagram.witness {a C : ℝ} {n : ℕ} (D : Diagram a C n) (hc : 0 ≤ C)
    (hl : 1 ≤ rootLog n) : Energy.Witness (mesh n) (rootLog n) C
      ((atMid n - a) / 2 - closedKernel (mesh n)) where
  c0 := hc
  l1 := hl
  g := D.graph
  m := D.label.symm (mid n)
  b := D.b
  d := difference D.v D.label
  midpoint := D.at_mid
  anchor := D.at_anchor
  mean := D.mean
  poincare := D.poincare
  R := fun i => residual D.v (D.label i)
  mass := total_residual D.ties D.label
  geometry := D.geometry
  corr := D.corr
  rem := D.rem
  split := D.split
  residual := D.small
  dissipation := D.dissipation
  sourceM := D.sourceM
  sourceB := D.sourceB

theorem GeometricInput.estimate {a : ℝ} (H : GeometricInput a) :
    ∃ A : ℝ, ∀ᶠ n in atTop,
      |(atMid n - a) / 2 - closedKernel (mesh n)| ≤ A * mesh n ^ 2 * rootLog n := by
  obtain ⟨C, hc, h⟩ := H
  refine ⟨4 * (C + C*C)^2 + C, ?_⟩
  have lt : Tendsto rootLog atTop atTop := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp scale_tendsto)
  filter_upwards [h, lt.eventually (eventually_ge_atTop 1)] with n hn hl
  exact hn.elim fun D => (D.witness hc hl).finish

def rate (a : ℝ) (n : ℕ) := scale n ^ 2 * (atMid n - a) / Real.log (scale n)

theorem GeometricInput.limit {a : ℝ} (H : GeometricInput a) :
    Tendsto (rate a) atTop (nhds (-(1 / (2 * Real.pi)))) :=
  H.estimate.elim fun _ e => transfer (f := fun n => atMid n - a) scale_tendsto e

theorem GeometricInput.asymptotic {a : ℝ} (H : GeometricInput a) :
    Asymptotics.IsBigO atTop
      (fun n => (atMid n - a) - (-(1 / (2 * Real.pi))) * Real.log (scale n) / scale n ^ 2)
      (fun n => Real.sqrt (Real.log (scale n)) / scale n ^ 2) :=
  H.estimate.elim fun _ e => transferBigO (f := fun n => atMid n - a) scale_tendsto e

theorem log_over_square :
    Tendsto (fun n => Real.log (scale n) / scale n ^ 2) atTop (nhds 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp scale_tendsto).div_atTop scale_tendsto
  simpa only [Function.comp_def, id, div_div, sq] using h

theorem GeometricInput.convergence {a : ℝ} (H : GeometricInput a) :
    Tendsto atMid atTop (nhds a) := by
  have h := (H.limit.mul log_over_square).add (tendsto_const_nhds (x := a))
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 1)] with n hn
  have hlog := Real.log_pos hn
  have hp := scale_pos n
  unfold rate
  field_simp
  exact sub_add_cancel _ _

/-- The original problem uses k = 6 * 2^r. -/
def sample (r : ℕ) := 3 * 2^r - 1

theorem degree_sample (r : ℕ) : degree (sample r) = 6 * 2^r := by
  have h : 0 < 2^r := Nat.pow_pos (by decide)
  unfold sample degree
  omega

theorem sample_tendsto : Tendsto sample atTop atTop := by
  apply tendsto_atTop_mono (f := fun r : ℕ => (2:ℕ)^r)
  · intro r
    have h : 0 < 2^r := Nat.pow_pos (by decide)
    unfold sample
    omega
  · exact tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem scale_sample (r : ℕ) : scale (sample r) = 6 * (2:ℝ)^r := by
  simp [scale, degree_sample]

theorem GeometricInput.sample_limit {a : ℝ} (H : GeometricInput a) :
    Tendsto (fun r : ℕ => (6 * (2:ℝ)^r)^2 * (atMid (sample r) - a) / Real.log (6 * 2^r))
      atTop (nhds (-(1 / (2 * Real.pi)))) := by
  simpa only [Function.comp_def, rate, scale_sample] using H.limit.comp sample_tendsto

theorem lead_neg : -(1 / (2 * Real.pi)) < 0 := neg_neg_of_pos (by positivity)

theorem GeometricInput.divergence {a : ℝ} (H : GeometricInput a) :
    Tendsto (fun n => scale n ^ 2 * (atMid n - a)) atTop atBot := by
  have ht := Real.tendsto_log_atTop.comp scale_tendsto
  apply (H.limit.neg_mul_atTop lead_neg ht).congr'
  filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 1)] with n hn
  exact div_mul_cancel₀ _ (Real.log_pos hn).ne'

/-- The limit of the actual midpoint weights. Convergence is a conclusion below. -/
def limitWeight : ℝ := limUnder atTop atMid

theorem GeometricInput.identify {a : ℝ} (H : GeometricInput a) : limitWeight = a :=
  H.convergence.limUnder_eq

/-- The explicit unproved obligation in this reduction. -/
def MissingBridge : Prop := ∃ a : ℝ, GeometricInput a

theorem MissingBridge.input (h : MissingBridge) : GeometricInput limitWeight :=
  h.elim fun _ H => H.identify.symm ▸ H

/-- The literal sample sequence posed in Problem 1. -/
def ProblemOne : Prop :=
  Tendsto atMid atTop (nhds limitWeight) ∧
  Tendsto (fun r : ℕ => (6 * (2:ℝ)^r)^2 * (atMid (sample r) - limitWeight) /
    Real.log (6 * 2^r)) atTop (nhds (-(1 / (2 * Real.pi)))) ∧ -(1 / (2 * Real.pi)) < 0

theorem problem_one_of_geometry (h : MissingBridge) : ProblemOne :=
  ⟨h.input.convergence, h.input.sample_limit, lead_neg⟩

theorem asymptotic_of_geometry (h : MissingBridge) :
    Asymptotics.IsBigO atTop
      (fun n => (atMid n - limitWeight) - (-(1 / (2 * Real.pi))) * Real.log (scale n) / scale n ^ 2)
      (fun n => Real.sqrt (Real.log (scale n)) / scale n ^ 2) :=
  h.input.asymptotic

theorem divergence_of_geometry (h : MissingBridge) :
    Tendsto (fun r : ℕ => (6 * (2:ℝ)^r)^2 * (atMid (sample r) - limitWeight)) atTop atBot := by
  simpa only [Function.comp_def, scale_sample] using h.input.divergence.comp sample_tendsto

/-- An unconditional limit for the Green integral alone. -/
theorem green_limit :
    Tendsto (fun n => scale n ^ 2 * (2 * Green.value (mesh n)) / Real.log (scale n))
      atTop (nhds (-(1 / (2 * Real.pi)))) := by
  apply transfer (f := fun n => 2 * Green.value (mesh n)) (C := 0) scale_tendsto
  apply Eventually.of_forall
  intro n
  rw [mesh, Green.value_eq (inv_pos.mpr (scale_pos n)), mul_div_cancel_left₀ _ two_ne_zero]
  simp [closedKernel]

end K3
