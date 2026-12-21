import LadderBox.CurrentIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Change of variables from h to w. -/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory Matrix Finset
open scoped Matrix ENNReal
variable {n : ℕ}

local instance : Measure.IsAddHaarMeasure (volume : Measure (P n)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n)) :=
    isAddHaarMeasure_volume_pi (Fin (n+1))
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure ℝ)
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n × V n × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure (V n × ℝ))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure (V n × V n × ℝ))

/-- The three versions of the change-of-variables theorem used below. -/
structure Transport (s t : Set (P n)) (f g : P n → ℝ) : Prop where
  integral : (∫ p in s, f p) = ∫ u in t, g u
  lintegral : (∫⁻ p in s, ENNReal.ofReal (f p)) = ∫⁻ u in t, ENNReal.ofReal (g u)
  integrable : IntegrableOn f s ↔ IntegrableOn g t

theorem Transport.trans {s t u : Set (P n)} {f g h : P n → ℝ}
    (h1 : Transport s t f g) (h2 : Transport t u g h) : Transport s u f h :=
  ⟨h1.integral.trans h2.integral, h1.lintegral.trans h2.lintegral,
    h1.integrable.trans h2.integrable⟩

theorem transport_of_jac {s t : Set (P n)} {f g : P n → ℝ} {F : P n → P n}
    (ht : MeasurableSet t) (hb : Set.BijOn F t s)
    (hf : ∀ p ∈ t, DifferentiableAt ℝ F p)
    (hj : ∀ p ∈ t, |jac F p| * f (F p) = g p) : Transport s t f g := by
  have hd : ∀ u ∈ t, HasFDerivWithinAt F (fderiv ℝ F u) t u :=
    fun u hu => (hf u hu).hasFDerivAt.hasFDerivWithinAt
  constructor
  · rw [← hb.image_eq, integral_image_eq_integral_abs_det_fderiv_smul volume ht hd hb.injOn]
    exact setIntegral_congr_fun ht (fun p hp => hj p hp)
  · rw [← hb.image_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hd hb.injOn]
    apply setLIntegral_congr_fun ht
    intro p hp
    dsimp only
    rw [← hj p hp, ENNReal.ofReal_mul (abs_nonneg _)]
    rfl
  · rw [← hb.image_eq,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ht hd hb.injOn]
    exact integrableOn_congr_fun (fun p hp => hj p hp) ht

def unweight (p : P n) : P n :=
  (p.1, p.2.1, p.2.2.1 / (p.1 * p.2.1), p.2.2.2)

def weight (p : P n) : P n :=
  (p.1, p.2.1, p.2.2.1 * (p.1 * p.2.1), p.2.2.2)

theorem unweight_maps : Set.MapsTo (unweight (n := n)) (region n) (region n) :=
  fun _ hp => ⟨hp.1, hp.2.1, fun i => div_pos (hp.2.2.1 i) (mul_pos (hp.1.2 i) (hp.2.1.2 i)),
    hp.2.2.2⟩

theorem unweight_bij (n : ℕ) : Set.BijOn unweight (region n) (region n) := by
  have he : Set.LeftInvOn weight unweight (region n) := by
    intro p hp
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext i
    exact div_mul_cancel₀ _ (mul_pos (hp.1.2 i) (hp.2.1.2 i)).ne'
  refine ⟨unweight_maps, he.injOn, ?_⟩
  intro p hp
  refine ⟨weight p, ⟨hp.1,hp.2.1,fun i =>
    mul_pos (hp.2.2.1 i) (mul_pos (hp.1.2 i) (hp.2.1.2 i)),hp.2.2.2⟩, ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext i
  exact mul_div_cancel_right₀ _ (mul_pos (hp.1.2 i) (hp.2.1.2 i)).ne'

theorem unweight_diff {p : P n} (hp : p ∈ region n) : DifferentiableAt ℝ unweight p := by
  unfold unweight
  apply DifferentiableAt.prodMk (by fun_prop)
  apply DifferentiableAt.prodMk (by fun_prop)
  apply DifferentiableAt.prodMk _ (by fun_prop)
  apply differentiableAt_pi.mpr
  intro i
  simp only [Pi.div_apply, Pi.mul_apply]
  fun_prop (disch := exact (mul_pos (hp.1.2 i) (hp.2.1.2 i)).ne')

theorem unweight_jac {p : P n} (hp : p ∈ region n) :
    |jac unweight p| = ∏ i, (p.1 i * p.2.1 i)⁻¹ := by
  have hd := unweight_diff hp
  let f := fun u : V n × V n × ℝ => (unweight (p.1,u)).2
  have h1 : jac unweight p = jac f p.2 :=
    jac_lower (x := p.1) (y := p.2) (f := fun q => (unweight q).2) hd.snd
  have h2 : DifferentiableAt ℝ f p.2 :=
    hd.snd.comp (f := fun u => (p.1,u)) p.2 (by fun_prop)
  let g := fun u : V n × ℝ => (f (p.2.1,u)).2
  have h3 : jac f p.2 = jac g p.2.2 :=
    jac_lower (x := p.2.1) (y := p.2.2) (f := fun q => (f q).2) h2.snd
  have h4 : DifferentiableAt ℝ g p.2.2 :=
    h2.snd.comp (f := fun u => (p.2.1,u)) p.2.2 (by fun_prop)
  have h5 : jac g p.2.2 = jac (fun v => v / (p.1 * p.2.1)) p.2.2.1 :=
    jac_upper (x := p.2.2.1) (y := p.2.2.2) (f := fun q => (g q).1) h4.fst
  have he : (fun v => v / (p.1 * p.2.1)) =
      fun v => diagonal (fun i => (p.1 i * p.2.1 i)⁻¹) *ᵥ v := by
    funext v i
    rw [mulVec_diagonal, Pi.div_apply, Pi.mul_apply, div_eq_mul_inv, mul_comm]
  rw [h1,h3,h5,he,jac_op,det_diagonal,abs_of_pos]
  exact prod_pos fun i _ => inv_pos.mpr (mul_pos (hp.1.2 i) (hp.2.1.2 i))

def R (p : P n) (i : Fin (n+1)) : ℝ :=
  1 + ∑ k : Fin (n+1) with k ≤ i, p.2.2.1 k *
    ((p.1 k)⁻¹ + (p.2.1 k)⁻¹ + p.2.2.2 / (p.1 k * p.2.1 k))

theorem R_eq {p : P n} (hp : p ∈ region n) (i) :
    R p i = potential p.1 p.2.1 (p.2.2.1 / (p.1 * p.2.1)) p.2.2.2 i := by
  unfold R potential
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Pi.div_apply, Pi.mul_apply]
  have h1 := (hp.1.2 k).ne'
  have h2 := (hp.2.1.2 k).ne'
  field_simp
  ring

def weightedDensity (x q : ℝ) (p : P n) : ℝ :=
  Real.exp (-x * p.2.2.2 - ∑ i, p.2.2.1 i) *
    ∏ i, ((p.2.2.1 i / (p.1 i * p.2.1 i * R p i ^ 2)) ^ q * (p.1 i * p.2.1 i)⁻¹)

theorem unweight_density (x q : ℝ) {p : P n} (hp : p ∈ region n) :
    |jac unweight p| * orderedDensity x q (unweight p) = weightedDensity x q p := by
  let f := fun i => R p i ^ 2 / (p.2.2.1 i / (p.1 i * p.2.1 i))
  have hf (i) : 0 ≤ f i := div_nonneg (sq_nonneg _)
    (div_pos (hp.2.2.1 i) (mul_pos (hp.1.2 i) (hp.2.1.2 i))).le
  have he (i) : p.2.2.1 i / (p.1 i * p.2.1 i * R p i ^ 2) = (f i)⁻¹ := by
    unfold f
    rw [inv_div, div_div]
  have hc (i) : p.2.2.1 i / (p.1 i * p.2.1 i) * p.1 i * p.2.1 i = p.2.2.1 i := by
    rw [mul_assoc, div_mul_cancel₀ _ (mul_pos (hp.1.2 i) (hp.2.1.2 i)).ne']
  simp only [unweight_jac hp, orderedDensity, unweight, weightedDensity, Pi.div_apply,
    Pi.mul_apply, hc, ← R_eq hp, he, prod_mul_distrib]
  rw [Real.finset_prod_rpow _ _ (fun i _ => inv_nonneg.mpr (hf i)),
    prod_inv_distrib f, Real.inv_rpow (prod_nonneg (fun i _ => hf i)), div_eq_mul_inv]
  unfold f
  ac_rfl

theorem schwinger_weighted (n : ℕ) (x q : ℝ) :
    Transport (positive n) (region n) (schwinger x q) (weightedDensity x q) := by
  have h : Transport (positive n) (region n) (schwinger x q) (orderedDensity x q) :=
    ⟨schwinger_integral n x q, schwinger_lintegral n x q, schwinger_integrable_iff n x q⟩
  exact h.trans (transport_of_jac (region_open n).measurableSet (unweight_bij n)
    (fun _ => unweight_diff) (fun _ => unweight_density x q))

end LadderBox.Ordered
