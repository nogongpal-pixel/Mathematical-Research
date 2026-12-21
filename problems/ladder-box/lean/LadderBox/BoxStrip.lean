import LadderBox.Strip
import LadderBox.Piece

open Filter Set
open scoped Topology
noncomputable section
namespace LadderBox.Ordered

variable {x : ℝ}

/-- The Schwinger integral is holomorphic on the full convergence strip. -/
theorem box_strip (n : ℕ) (hx : 0 < x) :
    AnalyticOnNhd ℂ (complexBox n x)
      {z : ℂ | 0 < z.re ∧ z.re < 1 / (2 * ((n + 1 : ℕ) : ℝ))} :=
  fun _ hz => complexBox_analytic (fun _ => box_integrable n hx) hz.1 hz.2


/-- A half-disk of the complex Schwinger integral agrees with a function
analytic at zero once the predicted pole is removed. The variable is q = -ε. -/
theorem complexBox_continuation (n : ℕ) (hx : 0 < x) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] 0, z ^ (2 * (n + 1)) * complexBox n x z = G z := by
  obtain ⟨F, hf, he⟩ := regularBox_continuation n hx
  have hG : AnalyticAt ℂ (fun z => F (-z)) 0 :=
    (show AnalyticAt ℂ F (-(0 : ℂ)) by simpa using hf).comp
      (show AnalyticAt ℂ (fun z : ℂ => -z) 0 from analyticAt_id.fun_neg)
  refine ⟨_, hG, right_germ_unique
    (F := fun z => z ^ (2 * (n + 1)) * complexBox n x z) ?_ hG ?_⟩
  · have hb : ∀ᶠ z : ℂ in 𝓝 0, z.re < 1 / (2 * ((n + 1 : ℕ) : ℝ)) :=
      Complex.continuous_re.continuousAt.tendsto.eventually_lt_const
        (by simp only [Complex.zero_re]; positivity)
    exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (hb.filter_mono nhdsWithin_le_nhds)).mono fun z hz =>
      (analyticAt_id.fun_pow (2 * (n + 1))).fun_mul (box_strip n hx z ⟨hz.1, hz.2⟩)
  · have ht : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
      simpa only [neg_zero] using (tendsto_neg_nhdsGT (a := (0 : ℝ)))
    refine (ht.eventually he).mono fun t h => ?_
    simpa only [regularBox, neg_neg, (even_two.mul_right (n+1)).neg_pow,
      complexBox_real n hx, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow] using h

/-- The same extension stated with an explicit disk of positive radius. -/
theorem complexBox_half_disk (n : ℕ) (hx : 0 < x) :
    ∃ (G : ℂ → ℂ) (R : ℝ), 0 < R ∧ AnalyticOnNhd ℂ G (Metric.ball 0 R) ∧
      ∀ z : ℂ, ‖z‖ < R → 0 < z.re →
        z ^ (2 * (n + 1)) * complexBox n x z = G z := by
  obtain ⟨G, hg, he⟩ := complexBox_continuation n hx
  obtain ⟨r, hr, ha⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhdsWithin_iff.mp he
  exact ⟨G, min r s, lt_min hr hs, fun _ hz => ha (Metric.ball_subset_ball (min_le_left _ _) hz),
    fun _ hz hp => hs' ⟨mem_ball_zero_iff.mpr (lt_min_iff.mp hz).2, hp⟩⟩

end LadderBox.Ordered
end
