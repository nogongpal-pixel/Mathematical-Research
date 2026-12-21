import LadderBox.OrderedBox
import LadderBox.Holomorphic
import Mathlib.Analysis.Analytic.IsolatedZeros

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace LadderBox.Ordered
variable {n : ℕ} {x : ℝ}

private theorem schwinger_domain (n : ℕ) : MeasurableSet (positive n) := by
  simp only [positive, setOf_and, setOf_forall]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.iInter; intro i |
    exact measurableSet_lt measurable_const (by fun_prop)

theorem chainMatrix_det_pos {p : P n} (hp : p ∈ positive n) : 0 < (chainMatrix p).det := by
  let r := voltage p.1 p.2.1 p.2.2.1 p.2.2.2
  have hr : ∀ i, 0 < r i := voltage_pos hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hf : Matrix.diagonal r * chainMatrix p * Matrix.diagonal r =
      chainLaplacian (resistance p.2.2.1 r) :=
    factor_voltage (a := p.1) (b := p.2.1) (c := p.2.2.1) (d := p.2.2.2)
      (voltage_spec hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
  rw [chain_det (fun i => (hr i).ne') hf]
  exact Finset.prod_pos fun i _ =>
    div_pos (pow_pos (inv_pos.mpr (hr i)) _) (resistance_pos hp.2.2.1 hr i)

private theorem matrix_cont (n : ℕ) : Continuous (chainMatrix (n := n)) := by
  unfold chainMatrix Q
  refine ((continuous_const.matrix_mul
    (continuous_snd.snd.fst.matrix_diagonal)).matrix_mul continuous_const).add
    (Continuous.matrix_diagonal (Continuous.add (by fun_prop) ?_))
  exact continuous_pi fun i => by simp only [Pi.single_apply]; split <;> fun_prop

theorem measurable_schwinger (n : ℕ) (x q : ℝ) :
    Measurable (schwinger (n := n) x q) := by
  have hd := (matrix_cont n).matrix_det.measurable
  have hi (i j : Fin (n+1)) : Measurable (fun p : P n => (chainMatrix p)⁻¹ i j) := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using
      hd.inv.mul ((matrix_cont n).matrix_adjugate.matrix_elem i j).measurable
  unfold schwinger Matrix.mulVec dotProduct
  exact ((Finset.measurable_sum Finset.univ fun i _ =>
    ((measurable_pi_apply i).comp measurable_fst).mul
      (Finset.measurable_sum Finset.univ fun j _ =>
        (hi i j).mul ((measurable_pi_apply j).comp measurable_snd.fst))).neg.sub
    (measurable_const.mul ((((measurable_pi_apply 0).comp measurable_snd.snd.fst).mul
      measurable_snd.snd.snd).mul (hi 0 (Fin.last n))))).exp.div (hd.pow measurable_const)

/-- The factor carrying the complex power of the positive determinant. -/
def schwingerTilt (p : P n) : ℝ := -Real.log (chainMatrix p).det

theorem schwinger_tilt (x q : ℝ) {p : P n} (hp : p ∈ positive n) :
    schwinger x 0 p * Real.exp (q * schwingerTilt p) = schwinger x q p := by
  simp only [schwinger, schwingerTilt, add_zero, Real.rpow_def_of_pos (chainMatrix_det_pos hp),
    mul_add, mul_neg, Real.exp_add, Real.exp_neg]
  rw [mul_comm q, ← div_eq_mul_inv, div_div]

/-- Schwinger integral for n+1 loops with complex regularization parameter.
The powers use the real logarithm on the positive orthant. -/
def complexBox (n : ℕ) (x : ℝ) (q : ℂ) : ℂ :=
  Complex.exp ((-((n : ℂ) + 1) * Real.eulerMascheroniConstant) * q) *
  Complex.exp ((Real.log x : ℂ) * (1 - ((n : ℂ) + 1) * q)) *
  ∫ p in positive n, (schwinger x 0 p : ℂ) * Complex.exp (q * (schwingerTilt p : ℂ))

theorem complexBox_real (n : ℕ) (hx : 0 < x) (q : ℝ) :
    complexBox n x q = (box n x q : ℂ) := by
  simp only [complexBox, box, Real.rpow_def_of_pos hx, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_natCast, ← integral_complex_ofReal]
  refine congrArg (_ * ·) (setIntegral_congr_fun (schwinger_domain n) fun p hp => ?_)
  rw [← schwinger_tilt x q hp, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]

private theorem real_slice {q : ℝ} (h : IntegrableOn (schwinger x q) (positive n)) :
    IntegrableOn (fun p => |schwinger x 0 p| * Real.exp (q * schwingerTilt p)) (positive n) := by
  refine h.congr_fun (fun p hp => ?_) (schwinger_domain n)
  rw [abs_of_nonneg (show 0 ≤ schwinger x 0 p from
    div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (chainMatrix_det_pos hp).le _)),
    schwinger_tilt x q hp]

/-- Holomorphy on the open convergence strip follows from the real-slice
integrability bound, without assuming any complex domination estimate. -/
theorem complexBox_analytic
    (h : ∀ u : ℝ, 0 < u → 2 * ((n + 1 : ℕ) : ℝ) * u < 1 →
      IntegrableOn (schwinger x u) (positive n))
    {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1 / (2 * ((n + 1 : ℕ) : ℝ))) :
    AnalyticAt ℂ (complexBox n x) z := by
  obtain ⟨u, hu, huz⟩ := exists_between hz
  obtain ⟨v, hzv, hv⟩ := exists_between hz'
  have hc (t : ℝ) (ht : 0 < t) (ht' : t < 1 / (2 * ((n + 1 : ℕ) : ℝ))) :=
    real_slice (h t ht (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp ht'))
  have hi := analytic_tilt_strip (measurable_schwinger n x 0)
    (show Measurable (schwingerTilt (n := n)) from (matrix_cont n).matrix_det.measurable.log.neg)
    (hc u hu (huz.trans hz')) (hc v (hz.trans hzv) hv) z huz hzv
  exact ((analyticAt_const.mul analyticAt_id).cexp.mul
    (analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).cexp).mul hi

open Metric

/-- Agreement on a right real germ identifies the continuation on a
right half-disk, even if the first function is undefined at zero. -/
theorem right_germ_unique {F G : ℂ → ℂ}
    (hF : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] 0, AnalyticAt ℂ F z)
    (hG : AnalyticAt ℂ G 0)
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t) :
    ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] 0, F z = G z := by
  obtain ⟨R, hR, ha⟩ := Metric.mem_nhdsWithin_iff.mp
    (hF.and (hG.eventually_analyticAt.filter_mono nhdsWithin_le_nhds))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨a, ha₀, ha'⟩ := exists_between (lt_min hR (show 0 < b from hb))
  have ht : Tendsto Complex.ofReal (𝓝[≠] a) (𝓝[≠] (a : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t h => fun e =>
        h (Complex.ofReal_injective e)⟩
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] a, F (t : ℂ) = G t :=
    mem_of_superset (mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds ha₀ (lt_min_iff.mp ha').2)) hsub
  have hc : Convex ℝ (ball (0 : ℂ) R ∩ {z : ℂ | 0 < z.re}) :=
    (convex_ball _ _).inter (convex_halfSpace_gt Complex.reLm.isLinear 0)
  have eq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (f := F) (g := G)
    (fun z hz => (ha hz).1) (fun z hz => (ha hz).2) hc.isPreconnected
    (z₀ := (a : ℂ)) ⟨by simpa [Real.norm_eq_abs, abs_of_pos ha₀] using (lt_min_iff.mp ha').1,
      ha₀⟩ (ht.frequently heq.frequently)
  exact Metric.mem_nhdsWithin_iff.mpr ⟨R, hR, fun _ hz => eq hz⟩

end LadderBox.Ordered
end
