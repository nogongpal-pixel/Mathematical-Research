import K3.Core

/-! The integral duality gap and a uniform estimate for a family of slack functions. -/

open Posture MeasureTheory Set Metric
noncomputable section

namespace K3

local instance dualCardFact : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

section Uniform

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

omit [CompactSpace X] [BorelSpace X] in
private theorem ball_mass_on {r : ℝ} (hr : 0 < r) {K : Set X} (hK : IsCompact K) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, d ≤ ν.real (ball x r) := by
  refine hK.induction_on (p := fun S => ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, d ≤ ν.real (ball x r))
    ⟨1, one_pos, by simp⟩ (fun _ _ hst ⟨d, hd, h⟩ => ⟨d, hd, fun x hx => h x (hst hx)⟩)
    ?_ ?_
  · exact fun _ _ ⟨d, hd, hs⟩ ⟨e, he, ht⟩ =>
      ⟨min d e, lt_min hd he, fun x hx =>
        hx.elim (fun h => (min_le_left _ _).trans (hs x h))
          (fun h => (min_le_right _ _).trans (ht x h))⟩
  refine fun x _ => ⟨ball x (r/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr)),
    ν.real (ball x (r/2)), ENNReal.toReal_pos (measure_ball_pos ν x (half_pos hr)).ne'
      (measure_ne_top ν _), fun y hy => measureReal_mono fun z hz => mem_ball.mpr ?_⟩
  linarith only [dist_triangle_right z y x, mem_ball.mp hy, mem_ball.mp hz]

/-- A uniform modulus for nonnegative functions with a common Lipschitz constant.
The smallness threshold is independent of the function. -/
theorem uniform_of_small_integral {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : X → ℝ, Continuous s → (∀ x, 0 ≤ s x) →
      (∀ x y, |s x - s y| ≤ L * dist x y) → (∫ x, s x ∂ν) < δ → ∀ x, s x < ε := by
  let r := ε / 2 / (L+1)
  obtain ⟨d, hd, hm⟩ := ball_mass_on (ν := ν) (show 0 < r by unfold r; positivity) isCompact_univ
  refine ⟨d * (ε/2), mul_pos hd (half_pos hε), fun s hs hn hl hi x => lt_of_not_ge fun hx => hi.not_ge ?_⟩
  have hi' : Integrable s ν := hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace s)
  refine (mul_le_mul_of_nonneg_right (hm x (mem_univ _)) (half_pos hε).le).trans
    (le_trans ?_ (setIntegral_le_integral (s := ball x r) hi' (Filter.Eventually.of_forall hn)))
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrable_const _) hi'.integrableOn measurableSet_ball fun y hy => ?_
  have hdist := (lt_div_iff₀ (show 0 < L + 1 by positivity)).mp (mem_ball.mp hy)
  linarith only [hdist, hx, (abs_le.mp (hl y x)).1, dist_nonneg (x := y) (y := x)]

end Uniform

/-- Ties have zero measure, so the cell integrals add up to the full integral. -/
theorem cell_integral {k : ℕ} [NeZero k] {v : Point k → ℝ} (ht : NoTies v)
    {q : Boundary → ℝ} (hq : Integrable q μ) :
    (∫ y, q y ∂μ) = ∑ α, ∫ y in cell v α, q y ∂μ := by
  have he := integral_iUnion_ae (s := lagCell (fun α => v α * k))
    (fun α => (measurableSet_lagCell _ α).nullMeasurableSet)
    (fun _ _ hab => ht hab) hq.integrableOn
  simpa only [cell_scale, iUnion_lagCell, setIntegral_univ, tsum_fintype] using he

/-- The actual cell masses integrate one constant per cell to the exact grid mean. -/
theorem integral_le_gridMean (k : ℕ) [NeZero k] {q : Boundary → ℝ} (hq : Integrable q μ)
    (F : Ambient → ℝ) (hF : ∀ α : Point k, ∀ y ∈ cell weight α, q y ≤ F (coord α)) :
    (∫ y, q y ∂μ) ≤ gridMean k F := by
  rw [cell_integral (weight_noTies k) hq, gridMean, Finset.sum_div]
  refine Finset.sum_le_sum fun α _ => ?_
  have hm : MeasurableSet (cell weight α) := by
    rw [cell_scale]
    exact measurableSet_lagCell _ _
  refine (setIntegral_mono_on hq.integrableOn (integrable_const (F (coord α))) hm
    (hF α)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, (weight_spec k).1, div_mul_eq_mul_div, one_mul]

/-- A slack function bounded on each actual cell by the comparison cost gap
has integral bounded by the difference of the two dual objectives. -/
theorem duality_gap (k : ℕ) [NeZero k] {u w : Boundary → ℝ} {f g : Ambient → ℝ}
    (hu : Continuous u) (hw : Continuous w) (hf : ∀ α : Point k, f (coord α) = weight α)
    (huα : ∀ α : Point k, ∀ y ∈ cell weight α, u y = pairing (coord α) y + weight α)
    (s : Boundary → ℝ) (hs : Continuous s)
    (hslack : ∀ α : Point k, ∀ y ∈ cell weight α, s y ≤ pairing (coord α) y + g (coord α) - w y) :
    (∫ y, s y ∂μ) ≤ (∫ y, u y ∂μ) - (∫ y, w y ∂μ) + gridMean k g - gridMean k f := by
  have hi : ∀ q : Boundary → ℝ, Continuous q → Integrable q μ :=
    fun q hq => hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace q)
  have h : (∫ y, s y - u y + w y ∂μ) ≤ gridMean k (fun x => g x - f x) := by
    refine integral_le_gridMean k ((hi s hs).sub (hi u hu) |>.add (hi w hw)) _ fun α y hy => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [huα α y hy, hf α, hslack α y hy]
  rw [integral_add (hi (fun y => s y - u y) (hs.sub hu)) (hi w hw),
    integral_sub (hi s hs) (hi u hu), gridMean, Finset.sum_sub_distrib, sub_div] at h
  unfold gridMean
  linarith only [h]

/-- The equal-volume weights maximize the finite-grid dual objective against
every feasible competitor. Only feasibility on the sampled grid is needed. -/
theorem weak_duality (k : ℕ) [NeZero k] {u w : Boundary → ℝ} {f g : Ambient → ℝ}
    (hu : Continuous u) (hw : Continuous w) (hf : ∀ α : Point k, f (coord α) = weight α)
    (huα : ∀ α : Point k, ∀ y ∈ cell weight α, u y = pairing (coord α) y + weight α)
    (hwg : ∀ α : Point k, ∀ y : Boundary, w y ≤ pairing (coord α) y + g (coord α)) :
    (∫ y, w y ∂μ) - gridMean k g ≤ (∫ y, u y ∂μ) - gridMean k f := by
  have h := duality_gap k (g := g) hu hw hf huα (fun _ => 0) continuous_const
    (fun α y _ => sub_nonneg.mpr (hwg α y))
  rw [integral_zero] at h
  linarith only [h]

end K3
