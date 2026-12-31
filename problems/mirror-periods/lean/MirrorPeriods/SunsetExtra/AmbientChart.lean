module

public import MirrorPeriods.SunsetExtra.AmbientPair

/-!
# Holomorphic charts and absolute termwise integration for the ambient coefficients
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


def chartIntegrand (n j k : ℕ) (a t : ℂ) (p : ℝ × ℝ) :=
  lagPair a 0 k p * bProduct n j (xyArg t p)

def chartTerm (n j k : ℕ) (a z : ℂ) :=
  ∫ p, chartIntegrand n j k a (a^2*z) p ∂quadrant

variable {n : ℕ} {a t z : ℂ}

theorem chart_meas (ha : a.re = 1) (n j k : ℕ) (t : ℂ) :
    AEStronglyMeasurable (chartIntegrand n j k a t) quadrant := by
  have hc : Continuous (bProduct n j) :=
    continuous_iff_continuousAt.mpr fun t => (bProduct_analytic n j t).continuousAt
  have hx : Continuous (xyArg t) := by unfold xyArg; fun_prop
  exact (lagPair_int ha 0 k).aestronglyMeasurable.mul (hc.comp hx).aestronglyMeasurable

theorem chart_int (hn : 0 < n) (ha : a.re = 1) (j k : ℕ) (ht : spread t < 1) :
    Integrable (chartIntegrand n j k a t) quadrant := by
  obtain ⟨δ,C,hδ,_,hC⟩ := bProduct_growth hn ht (Real.sqrt_nonneg ‖t‖)
  refine ((pairMass_int k hδ).const_mul (‖a‖^2*C)).mono' (chart_meas ha _ _ _ t) ?_
  filter_upwards [ae_quadrant] with p hp
  exact lagPair_bound ha k (hC j t p.1 p.2 hp.1.le hp.2.le le_rfl le_rfl)

theorem chart_analytic (hn : 0 < n) (ha : a.re = 1) (j k : ℕ) :
    AnalyticOnNhd ℂ (chartTerm n j k a) (ambientDomain a) := by
  intro z hz
  change spread (a^2*z) < 1 at hz
  obtain ⟨θ, hθ, hθ'⟩ := exists_between hz
  let M := Real.sqrt ‖a^2*z‖ + 1
  obtain ⟨δ,C,hδ,_,hC⟩ := bProduct_growth hn hθ' (show 0 ≤ M by unfold M; positivity)
  have hs : {w : ℂ | spread (a^2*w) < θ ∧ Real.sqrt ‖a^2*w‖ < M} ∈ 𝓝 z := by
    have hc : Continuous (fun w:ℂ => a^2*w) := continuous_const.mul continuous_id
    exact inter_mem ((spread_cont.comp hc).continuousAt.eventually (gt_mem_nhds hθ))
      ((Real.continuous_sqrt.comp hc.norm).continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  refine analytic_param_integral (F := fun w => chartIntegrand n j k a (a^2*w)) hs
    (fun _ _ => chart_meas ha _ _ _ _) ?_ ((pairMass_int k hδ).const_mul (‖a‖^2*C)) ?_
  · refine ae_of_all _ (fun p w _ => ?_)
    exact analyticAt_const.mul ((bProduct_analytic _ _ _).comp
      (((analyticAt_const.mul analyticAt_id).mul analyticAt_const).mul analyticAt_const))
  filter_upwards [ae_quadrant] with p hp w hw
  exact lagPair_bound ha k (hC j _ _ _ hp.1.le hp.2.le hw.1.le hw.2.le)

theorem spread_norm_lt (ht : ‖t‖ < 1) : spread (‖t‖ : ℂ) < 1 := by
  rw [spread_lt_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    Complex.ofReal_re]
  linarith

theorem chart_sum (hn : 0 < n) (ha : a.re = 1) (j k : ℕ)
    (hz : z ∈ smallDomain a) :
    HasSum (fun m => (weightedMoment n m j : ℂ) * z^m * coeff k ((lagJet a m)^2))
      (chartTerm n j k a z) := by
  let t := a^2*z
  let F (m : ℕ) (p : ℝ × ℝ) := lagPair a 0 k p * (bProductCoeff n j m * (xyArg t p)^m)
  have hs (p : ℝ × ℝ) : HasSum (fun m => ‖F m p‖)
      (‖lagPair a 0 k p‖ * ‖bProduct n j (‖xyArg t p‖ : ℂ)‖) := by
    simpa only [F, norm_mul] using
      (bProduct_norm_sum n j (xyArg t p)).mul_left ‖lagPair a 0 k p‖
  have hi : Integrable (fun p => ∑' m, ‖F m p‖) quadrant := by
    refine (chart_int hn ha j k (spread_norm_lt (show ‖t‖ < 1 from hz))).norm.congr ?_
    filter_upwards [ae_quadrant] with p hp
    rw [(hs p).tsum_eq]
    simp [chartIntegrand, xyArg, abs_of_pos hp.1, abs_of_pos hp.2]
  have he (m : ℕ) : F m = fun p => (weightedMoment n m j : ℂ) * z^m * lagPair a m k p :=
    funext (lagPair_scale a z n j k m)
  have hm (m : ℕ) : AEStronglyMeasurable (F m) quadrant := by
    rw [he]
    exact ((lagPair_int ha m k).const_mul _).aestronglyMeasurable
  have h := hasSum_integral_of_dominated_convergence (f := chartIntegrand n j k a t)
    (fun m p => ‖F m p‖) hm (fun _ => ae_of_all _ fun _ => le_rfl)
    (ae_of_all _ fun p => (hs p).summable) hi
    (ae_of_all _ fun p => (bProduct_sum n j (xyArg t p)).mul_left (lagPair a 0 k p))
  simpa only [he, integral_const_mul, lagPair_integral ha, chartTerm, t] using h

end MirrorPeriods.Sunset