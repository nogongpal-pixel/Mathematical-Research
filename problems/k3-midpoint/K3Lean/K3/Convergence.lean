import K3.Envelope
import K3.Dual
import K3.Segments
import K3.Grid
import K3.Sample

/-! Uniform convergence via comparison of finite dual objectives.
No continuum regularity or diagram assumptions are used in the convergence proof. -/
open Filter MeasureTheory
noncomputable section
namespace K3
namespace Convergence

local instance : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

theorem gap_integral (k m : ℕ) [NeZero k] [NeZero m] :
    (∫ y, gap k m y ∂μ) ≤
      (gridMean k (V m) - gridMean m (V m)) + (gridMean m (V k) - gridMean k (V k)) := by
  have h := duality_gap k (f := V k) (g := V m)
    (U_lipschitz k).continuous (U_lipschitz m).continuous V_grid U_cell
    (gap k m) (gap_cont k m) (gap_on m)
  have h' := weak_duality m (f := V m) (g := V k)
    (U_lipschitz m).continuous (U_lipschitz k).continuous V_grid U_cell
    (fun α => feasible k (coord α))
  linarith only [h, h']

theorem gap_integral_bound (k m : ℕ) [NeZero k] [NeZero m] :
    (∫ y, gap k m y ∂μ) ≤ 12 * (1/(k:ℝ) + 1/(m:ℝ)) := by
  have h := (le_abs_self _).trans (gridMean_bound (V_lipschitz m) k m)
  have h' := (le_abs_self _).trans (gridMean_bound (V_lipschitz k) m k)
  norm_num only [NNReal.coe_ofNat] at h h'
  linarith only [gap_integral k m, h, h']

theorem V_uniform_cauchy {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ K, ∀ x : Ambient, |V k x - V m x| < ε := by
  obtain ⟨δ, hδ, hosc⟩ := common_support_tolerance (half_pos he)
  obtain ⟨r, hr, hsup⟩ := uniform_of_small_integral (ν := μ) (L := 8) (by norm_num) hδ
  obtain ⟨K, hK⟩ := gridMean_uniform (half_pos hr)
  refine ⟨K+1, fun k hk m hm x => ?_⟩
  have : NeZero k := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have h₁ := (le_abs_self _).trans_lt (hK k m (by omega) (by omega) _ (V_lipschitz m))
  have h₂ := (le_abs_self _).trans_lt (hK m k (by omega) (by omega) _ (V_lipschitz k))
  have hi := (gap_integral k m).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves r))
  have hg := hsup _ (gap_cont k m) (gap_nonneg k m) (gap_abs k m) hi
  exact (V_cross_abs k m (hosc _ _ (gap_supports k m hg)) x).trans_lt (half_lt_self he)

theorem V_cauchy (x : Ambient) : CauchySeq (fun k => V k x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨K, hK⟩ := V_uniform_cauchy he
  exact ⟨K, fun k hk m hm => by rw [Real.dist_eq]; exact hK k hk m hm x⟩

def limitPotential (x : Ambient) := limUnder atTop (fun k => V k x)

theorem V_tendsto (x : Ambient) :
    Tendsto (fun k => V k x) atTop (nhds (limitPotential x)) :=
  (cauchySeq_tendsto_of_complete (V_cauchy x)).elim fun _ h =>
    by simpa only [limitPotential, h.limUnder_eq] using h

theorem V_uniform : TendstoUniformly V limitPotential atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  obtain ⟨K, hK⟩ := V_uniform_cauchy (half_pos he)
  filter_upwards [eventually_ge_atTop K] with k hk
  intro x
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (le_of_tendsto (tendsto_const_nhds.sub (V_tendsto x)).abs
    ((eventually_ge_atTop K).mono fun m hm => (hK k hk m hm x).le)) (half_lt_self he)

theorem weights_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ α : Point k, |weight α - limitPotential (coord α)| < ε := by
  filter_upwards [Metric.tendstoUniformly_iff.mp V_uniform ε he, eventually_gt_atTop 0] with k hk hk0
  have : NeZero k := ⟨hk0.ne'⟩
  intro α
  simpa only [Real.dist_eq, V_grid, abs_sub_comm (limitPotential _)] using hk (coord α)

theorem degree_tendsto : Tendsto degree atTop atTop :=
  tendsto_atTop_mono (fun n => show id n ≤ degree n by unfold degree id; omega) tendsto_id

theorem mid_tendsto : Tendsto atMid atTop (nhds (limitPotential midPoint)) :=
  ((V_tendsto midPoint).comp degree_tendsto).congr
    (fun n => (atMid_eq n).symm)

theorem identify : limitWeight = limitPotential midPoint := mid_tendsto.limUnder_eq

end Convergence
open Convergence

/-- Unconditional convergence of the actual normalized midpoint weights. -/
theorem midpoint_convergence : Tendsto atMid atTop (nhds limitWeight) :=
  identify.symm ▸ mid_tendsto

theorem sample_convergence : Tendsto (atMid ∘ sample) atTop (nhds limitWeight) :=
  midpoint_convergence.comp sample_tendsto

theorem problem_one_iff_discrepancy :
    ProblemOne ↔ Tendsto (discrepancy limitWeight) atTop (nhds 0) :=
  problem_one_iff.trans ⟨fun h => h.2, fun h => ⟨midpoint_convergence, h⟩⟩

theorem problem_one_of_sample_geometry {a : ℝ} (h : SampleInput a) : ProblemOne :=
  problem_one_of_sample h (tendsto_nhds_unique sample_convergence h.convergence ▸ midpoint_convergence)

end K3
