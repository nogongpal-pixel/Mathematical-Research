module

public import MirrorPeriods.MomentsExtra.Cauchy

/-!
# Continuous boundary values for locally Lipschitz densities
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real NNReal


def remainder (g : ℝ → ℝ) (t : ℂ) (v : ℝ) : ℂ := ((g v - g t.re : ℝ) : ℂ) / (t-v)

def extension (g : ℝ → ℝ) (t : ℂ) : ℂ :=
  (∫ v in V, remainder g t v) + (g t.re:ℂ) * primitive t

variable {g : ℝ → ℝ} {u : ℝ} {t : ℂ}

theorem norm_kernel_bound (ht : t.im < 0) (v : ℝ) :
    ‖(t-v)⁻¹‖ ≤ |t.im|⁻¹ := by
  rw [norm_inv]
  rw [← one_div, ← one_div]
  refine one_div_le_one_div_of_le (abs_pos.mpr ht.ne) ?_
  simpa using Complex.abs_im_le_norm (t-v)

theorem RegularWeight.extension_eq (hg : RegularWeight g) (ht : t.im < 0) :
    extension g t = cauchy g t := by
  have hi : IntegrableOn (fun v : ℝ => (g v:ℂ) * (t-v)⁻¹) V :=
    hg.int.ofReal.mul_bdd (kernel_cont ht).aestronglyMeasurable
      (ae_of_all _ <| norm_kernel_bound ht)
  have hj : IntegrableOn (fun v : ℝ => (g t.re:ℂ) * (t-v)⁻¹) V :=
    ((kernel_cont ht).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).const_mul _
  simp only [extension, remainder, cauchy, Complex.ofReal_sub, div_eq_mul_inv, sub_mul]
  rw [integral_sub hi hj, integral_const_mul (g t.re:ℂ), kernel_integral ht, sub_add_cancel]

theorem extension_im (g : ℝ → ℝ) (hu : u ∈ V) :
    (extension g u).im = g u * π := by
  simp only [extension, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, primitive_im hu, remainder]
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_div, integral_complex_ofReal]
  simp

theorem dist_re_bound (t : ℂ) (v : ℝ) : dist v t.re ≤ ‖t-v‖ := by
  simpa only [dist_comm v, Real.dist_eq, Complex.sub_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm (t-v)

theorem remainder_local {K : ℝ≥0} {s : Set ℝ} (hl : LipschitzOnWith K g s)
    {v : ℝ} (hv : v ∈ s) (ht : t.re ∈ s) : ‖remainder g t v‖ ≤ K := by
  rw [remainder, norm_div, Complex.norm_real, ← dist_eq_norm]
  by_cases he : t - (v:ℂ) = 0
  · simp [he]
  rw [div_le_iff₀ (norm_pos_iff.mpr he)]
  exact (hl.dist_le_mul v hv t.re ht).trans
    (mul_le_mul_of_nonneg_left (dist_re_bound t v) K.2)

theorem remainder_away {r C v : ℝ} (hr : 0 < r) (hc : ‖g t.re‖ ≤ C)
    (hv : r ≤ dist v t.re) : ‖remainder g t v‖ ≤ (‖g v‖+C)/r := by
  rw [remainder, norm_div, Complex.norm_real]
  exact div_le_div₀ (add_nonneg (norm_nonneg _) ((norm_nonneg _).trans hc))
    ((norm_sub_le _ _).trans (by gcongr)) hr (hv.trans (dist_re_bound t v))

theorem LipNear.remainder_bound (hl : LipNear g u) (hg : IntegrableOn g V) :
    ∃ b : ℝ → ℝ, IntegrableOn b V ∧ ∀ᶠ t in 𝓝 (u:ℂ), ∀ v, ‖remainder g t v‖ ≤ b v := by
  obtain ⟨K, s, hs, hk⟩ := hl
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let r := δ/2
  let C := ‖g u‖ + 1
  have hr : 0 < r := half_pos hδ
  have hi : IntegrableOn (fun v => (K:ℝ) + (‖g v‖+C)/r) V :=
    (integrableOn_const (by simp [V])).add
      ((hg.norm.add (integrableOn_const (by simp [V]))).div_const _)
  refine ⟨_, hi, ?_⟩
  have ht : Tendsto Complex.re (𝓝 (u:ℂ)) (𝓝 u) := Complex.continuous_re.continuousAt
  have hb : ∀ᶠ x in 𝓝 u, ‖g x‖ < C :=
    (hk.continuousOn.continuousAt hs).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  filter_upwards [ht.eventually hb, ht.eventually (Metric.ball_mem_nhds u hr)] with t hbt ht' v
  rcases le_or_gt r (dist v t.re) with h | h
  · exact (remainder_away hr hbt.le h).trans (le_add_of_nonneg_left K.2)
  have hm : t.re ∈ s := hsub <| Metric.mem_ball.mpr (ht'.trans <| half_lt_self hδ)
  have hv : v ∈ s := hsub <| Metric.mem_ball.mpr
    ((dist_triangle v t.re u).trans_lt ((add_lt_add h ht').trans_eq (add_halves δ)))
  exact (remainder_local hk hv hm).trans (le_add_of_nonneg_right (by unfold C; positivity))

theorem RegularWeight.extension_cont (hg : RegularWeight g) (hu : u ∈ V) :
    ContinuousAt (extension g) (u:ℂ) := by
  have hl := hg.localLip u hu
  have hc : ContinuousAt (fun t : ℂ => (g t.re:ℂ)) (u:ℂ) :=
    Complex.continuous_ofReal.continuousAt.comp
      (hl.continuous.comp Complex.continuous_re.continuousAt)
  obtain ⟨b, hb, hm⟩ := hl.remainder_bound hg.int
  refine ContinuousAt.add ?_ (hc.mul (primitive_cont hu))
  refine continuousAt_of_dominated (F := remainder g) ?_ ?_ hb ?_
  · refine Eventually.of_forall (fun t => Measurable.aestronglyMeasurable ?_)
    have h := hg.measurable
    unfold remainder
    fun_prop
  · exact hm.mono (fun t h => ae_of_all _ h)
  have ha : ∀ᵐ v : ℝ, u ≠ v := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae ha] with v hv
  simp only [remainder, Complex.ofReal_sub]
  exact (continuousAt_const.sub hc).div (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hv))

end MirrorPeriods.Moments
