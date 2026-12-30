import K3.Midpoint

/-! A reduction that only needs geometry on degrees 6 * 2^r.
The even-degree limit can be supplied independently, or obtained from
GeometricInput. The last equivalence isolates the exact error still to bound. -/
open Filter
noncomputable section
namespace K3

def center (r : ℕ) : Point (degree (sample r)) :=
  Posture.Site.mk ![2*2^r,2*2^r,2*2^r,0] (Posture.mem_sites.mpr
    ⟨by simp [Fin.sum_univ_succ, degree_sample]; ring, ⟨3,rfl⟩⟩)

theorem center_zero (r : ℕ) : weight (center r) = 0 := by
  refine weight_zero.mpr ⟨3, rfl, ?_⟩
  have he (i : Fin 4) (h : i ≠ 3) : center r i = 2 * 2^r := by
    fin_cases i <;> first | rfl | exact False.elim (h rfl)
  intro i j hi hj
  rw [he i hi, he j hj]
  exact Nat.le_succ _

def sampleScale (r : ℕ) : ℝ := 6 * 2^r

theorem sampleScale_eq : sampleScale = scale ∘ sample :=
  funext fun r => (scale_sample r).symm

theorem sampleScale_tendsto : Tendsto sampleScale atTop atTop :=
  sampleScale_eq.symm ▸ scale_tendsto.comp sample_tendsto

/-- No large odd degrees or other even degrees enter this condition. -/
def SampleInput (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in atTop, Nonempty (Diagram a C (sample r))

theorem GeometricInput.to_sample {a : ℝ} (H : GeometricInput a) : SampleInput a :=
  H.elim fun C h => ⟨C, h.1, sample_tendsto.eventually h.2⟩

def sampledRate (a : ℝ) (r : ℕ) :=
  sampleScale r ^ 2 * (atMid (sample r) - a) / Real.log (sampleScale r)

theorem SampleInput.limit {a : ℝ} (H : SampleInput a) :
    Tendsto (sampledRate a) atTop (nhds (-(1 / (2 * Real.pi)))) := by
  obtain ⟨C, hc, h⟩ := H
  apply transfer (f := fun r => atMid (sample r) - a) (C := 4 * (C + C*C)^2 + C) sampleScale_tendsto
  have lt : Tendsto rootLog atTop atTop := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp scale_tendsto)
  filter_upwards [h, (lt.comp sample_tendsto).eventually (eventually_ge_atTop 1)] with r hr hl
  rw [sampleScale_eq]
  exact hr.elim fun D => (D.witness hc hl).finish

theorem SampleInput.convergence {a : ℝ} (H : SampleInput a) :
    Tendsto (atMid ∘ sample) atTop (nhds a) := by
  have h := (H.limit.mul (log_over_square.comp sample_tendsto)).add (tendsto_const_nhds (x := a))
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [sampleScale_tendsto.eventually (eventually_gt_atTop 1)] with r hr
  have hlog := Real.log_pos hr
  have hp : 0 < sampleScale r := zero_lt_one.trans hr
  change sampledRate a r * (Real.log (scale (sample r)) / scale (sample r) ^ 2) + a = atMid (sample r)
  rw [show scale (sample r) = sampleScale r from scale_sample r, sampledRate]
  field_simp
  exact sub_add_cancel _ _

/-- Allows an independently given continuum limit a. -/
theorem problem_one_of_sample {a : ℝ} (h : SampleInput a)
    (ha : Tendsto atMid atTop (nhds a)) : ProblemOne := by
  unfold ProblemOne limitWeight
  rw [ha.limUnder_eq]
  exact ⟨ha, h.limit, lead_neg⟩

def greenRate (r : ℕ) :=
  sampleScale r ^ 2 * (2 * Green.value (mesh (sample r))) / Real.log (sampleScale r)

theorem sample_green_limit :
    Tendsto greenRate atTop (nhds (-(1 / (2 * Real.pi)))) := by
  unfold greenRate
  simpa only [Function.comp_def, scale_sample, sampleScale] using green_limit.comp sample_tendsto

/-- The true midpoint error after subtracting the computed Green contribution.
This definition uses only the normalized equal-volume weights and the integral. -/
def discrepancy (a : ℝ) (r : ℕ) :=
  sampleScale r ^ 2 * (atMid (sample r) - a - 2 * Green.value (mesh (sample r))) /
    Real.log (sampleScale r)

theorem discrepancy_eq (a : ℝ) : discrepancy a = fun r => sampledRate a r - greenRate r := by
  funext r
  simp only [discrepancy, sampledRate, greenRate, mul_sub, sub_div]

/-- Independently of any particular geometric construction, this is the exact
necessary and sufficient comparison for the coefficient. -/
theorem sample_limit_iff (a : ℝ) :
    Tendsto (sampledRate a) atTop (nhds (-(1 / (2 * Real.pi)))) ↔
    Tendsto (discrepancy a) atTop (nhds 0) := by
  rw [discrepancy_eq]
  constructor
  · intro h
    simpa only [sub_self] using h.sub sample_green_limit
  · intro h
    simpa only [zero_add, sub_add_cancel] using h.add sample_green_limit

theorem problem_one_iff :
    ProblemOne ↔ Tendsto atMid atTop (nhds limitWeight) ∧
      Tendsto (discrepancy limitWeight) atTop (nhds 0) :=
  ⟨fun h => ⟨h.1, (sample_limit_iff _).mp h.2.1⟩,
   fun h => ⟨h.1, (sample_limit_iff _).mpr h.2, lead_neg⟩⟩

end K3
