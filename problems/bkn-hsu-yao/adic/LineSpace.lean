/-
Model ID: GPT-6 (exact ID unavailable)
Schwartz space on Q₅×, with its logarithmic height and all powers.
A proof of locality on the affine line for any family of inverse factors
with nonzero constant terms.
-/
import LineRegular
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open MeasureTheory Filter Topology
namespace BKN.Five.Line

variable {f g : Fˣ → ℂ} {D : Inverses}

def height (z : Fˣ) : ℝ := 1 + Real.log (max ‖(z:F)‖ ‖(↑z⁻¹:F)‖)
def weight (r : ℝ) (k : ℕ) (z : Fˣ) := ‖(z:F)‖ ^ r * height z ^ k

def Rapid (f : Fˣ → ℂ) :=
  ∀ᶠ r : ℝ in atTop, ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖f z‖ * weight r k z ≤ C

def Schwartz (D : Inverses) (f : Fˣ → ℂ) : Prop :=
  IsLocallyConstant f ∧ UnitFinite f ∧ Reg D f ∧ Rapid f


lemma height_eq (z : Fˣ) :
    height z = 1 + Real.log (max ((5:ℝ) ^ (-level z)) ((5:ℝ) ^ level z)) := by
  rw [height,Units.val_inv_eq_inv_val,norm_inv,valuation,← zpow_neg,neg_neg]

lemma height_pos (z : Fˣ) : 0 < height z := by
  refine add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg ?_)
  rw [Units.val_inv_eq_inv_val,norm_inv]
  exact le_max_iff.mpr ((le_total (1:ℝ) ‖(z:F)‖).imp_right ((one_le_inv₀ (norm_pos_iff.mpr z.ne_zero)).mpr))

lemma weight_pos (r : ℝ) (k : ℕ) (z : Fˣ) : 0 < weight r k z :=
  mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr z.ne_zero) r) (pow_pos (height_pos z) _)

lemma weight_lc (r : ℝ) (k : ℕ) : IsLocallyConstant (weight r k) := by
  have eq : weight r k = (fun n : ℤ => ((5:ℝ)^(-n))^r *
      (1+Real.log (max ((5:ℝ)^(-n)) ((5:ℝ)^n)))^k) ∘ level := by
    funext z
    rw [weight, height_eq,valuation, Function.comp_apply]
  exact eq.symm ▸ level_lc.comp _

lemma rapid_compact (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    Rapid f := by
  refine Eventually.of_forall fun r k => ?_
  have co := hf.continuous.norm.mul (weight_lc r k).continuous
  obtain ⟨C,hC⟩ := hc.isCompact.bddAbove_image co.continuousOn
  refine ⟨max 0 C, fun z => ?_⟩
  by_cases h : f z = 0
  · simp [h]
  exact le_max_of_le_right (hC (Set.mem_image_of_mem _ (subset_tsupport _ h)))

lemma Rapid.combine (hf : Rapid f) (hg : Rapid g) (c : ℂ) :
    Rapid (fun z => c * f z + g z) := by
  filter_upwards [hf,hg] with r hr hs k
  obtain ⟨C,h⟩ := hr k
  obtain ⟨B,b⟩ := hs k
  refine ⟨‖c‖ * C + B, fun z => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (weight_pos r k z).le).trans ?_
  rw [add_mul, norm_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)) (b z)

lemma Schwartz.uniform (hf : Schwartz D f) : Uniform f := Line.uniform hf.1 hf.2.1

lemma Schwartz.combine (hf : Schwartz D f) (hg : Schwartz D g) (c : ℂ) :
    Schwartz D (fun z => c * f z + g z) := by
  have h : Uniform (fun z => c * f z + g z) := by
    filter_upwards [hf.uniform,hg.uniform] with u hu hv z
    rw [hu z,hv z]
  exact ⟨lc h,finite_of_uniform h,hf.2.2.1.combine hg.2.2.1 c,hf.2.2.2.combine hg.2.2.2 c⟩

theorem schwartz_compact (D : Inverses) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    Schwartz D f :=
  ⟨hf, finite_of_uniform (compact_uniform hf hc), reg_compact D hf hc, rapid_compact hf hc⟩

theorem unit_iff_compact (hd : ∀ ω, D ω = 1) :
    Schwartz D f ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  ⟨fun h => ⟨h.1, unit_compact h.uniform hd h.2.2.1⟩,fun h => schwartz_compact D h.1 h.2⟩

variable {h : F → ℂ}

lemma near_zero (hh : IsLocallyConstant h) :
    ∃ b : ℤ, ∀ z : Fˣ, b < level z → h z = h 0 := by
  obtain ⟨ε,hε,ha⟩ := Metric.eventually_nhds_iff.mp ((IsLocallyConstant.iff_eventually_eq _).mp hh 0)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt ε⁻¹ (by norm_num : (1:ℝ) < 5)
  refine ⟨b,fun z hz => ha ?_⟩
  rw [dist_zero_right,valuation,zpow_neg,inv_lt_comm₀ (by positivity) hε]
  rw [← zpow_natCast] at hb
  exact hb.trans_le (zpow_right_mono₀ (by norm_num : (1:ℝ) ≤ 5) hz.le)

theorem correction (hd : Nonzero D) (hf : Schwartz D f) (hh : IsLocallyConstant h) :
    HasCompactSupport (fun z : Fˣ => (h z - h 0) * f z) := by
  obtain ⟨a,ha⟩ := lower_support hf.uniform hd hf.2.2.1
  obtain ⟨b,hb⟩ := near_zero hh
  apply bounded_compact a b
  · intro z hz
    rw [ha z hz, mul_zero]
  intro z hz
  rw [hb z hz,sub_self,zero_mul]

/-- Conjecture 1.5 for the standard one-dimensional monoid over Q₅.
The inverse polynomials need only have nonzero constant terms. -/
theorem locality (hd : Nonzero D) (hf : Schwartz D f) (hh : IsLocallyConstant h) :
    Schwartz D (restriction h * f) := by
  have hg : IsLocallyConstant (fun z : Fˣ => (h z - h 0) * f z) :=
    ((hh.comp_continuous Units.continuous_val).sub (IsLocallyConstant.const (h 0))).mul hf.1
  have ss := hf.combine (schwartz_compact D hg (correction hd hf hh)) (h 0)
  have eq : restriction h * f = fun z : Fˣ => h 0 * f z + (h z - h 0) * f z := by
    funext z
    rw [Pi.mul_apply,restriction,sub_mul, add_sub_cancel]
  exact eq.symm ▸ ss

end BKN.Five.Line
#print axioms BKN.Five.Line.schwartz_compact
#print axioms BKN.Five.Line.unit_iff_compact
#print axioms BKN.Five.Line.correction
#print axioms BKN.Five.Line.locality
