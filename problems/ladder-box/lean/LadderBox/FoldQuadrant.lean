import LadderBox.Outer
import LadderBox.ScalarZeta

/-! # Exact folding of the integral across zero to the open unit square -/
namespace LadderBox.Double
noncomputable section
open MeasureTheory Real Set
local notation "U" => Ioo (0 : ℝ) 1

def rowThree (a s t : ℝ) :=
  log ((1+(s+t+s*t)/a)/((1+s/a)*(1+t/a))) / (s*t)

def rowFive (a s t : ℝ) :=
  log ((1+t+s*t+a*s)/((1+t)*(1+a*s))) / (s*t)

def rowTen (a s t : ℝ) :=
  log ((1+s+t+a*s*t)/((1+s)*(1+t))) / (s*t)

def squareMean (f : ℝ → ℝ → ℝ) := ∫ s in U, ∫ t in U, f s t

private theorem fold_inv {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), f t) = (∫ t in U, f t) + ∫ t in U, (t^2)⁻¹ * f t⁻¹ := by
  have img : (fun t : ℝ => t⁻¹) '' U = Ioi 1 :=
    Subset.antisymm (Set.image_subset_iff.mpr (fun _ ht => one_lt_inv_iff₀.mpr ht))
      (fun t ht => ⟨t⁻¹, ⟨inv_pos.mpr (lt_trans zero_lt_one ht), inv_lt_one_of_one_lt₀ ht⟩,
        inv_inv t⟩)
  have der : ∀ t ∈ U, HasDerivWithinAt (fun t => t⁻¹) (-(t^2)⁻¹) U t :=
    fun t ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (h.mono_set Ioc_subset_Ioi_self)
      (h.mono_set (Ioi_subset_Ioi zero_le_one)), integral_Ioc_eq_integral_Ioo, ← img,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der inv_injective.injOn f]
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_pow, sq_abs]

variable {a s t : ℝ}

theorem across_three (ha : 0 < a) (hs : s ∈ U) (ht : t ∈ U) :
    across a s t = rowThree a s t := by
  have sp := hs.1
  have tp := ht.1
  rw [across_expanded tp sp, if_pos ht.2, if_pos hs.2, if_pos ⟨ht.2,hs.2⟩, mul_comm t s,
    rowThree, ← log_div (by positivity) (by positivity),
    ← log_div (by positivity) (by positivity), ← log_mul (by positivity) ha.ne']
  congr 2
  field_simp
  ring

theorem across_five (ha : 0 < a) (hs : s ∈ U) (ht : t ∈ U) :
    (s^2)⁻¹ * across a s⁻¹ t = rowFive a s t := by
  have sp := hs.1
  have tp := ht.1
  have sn := (one_lt_inv₀ sp).mpr hs.2
  rw [across_expanded tp (inv_pos.mpr sp), if_pos ht.2, if_neg sn.not_gt,
    if_neg (fun h => sn.not_gt h.2), sub_zero, add_zero,
    ← log_div (by positivity) (by positivity), rowFive]
  have he : (t*s⁻¹+t+s⁻¹+a)/((1+t)*(1+s⁻¹)) / ((s⁻¹+a)/(1+s⁻¹)) =
      (1+t+s*t+a*s)/((1+t)*(1+a*s)) := by
    field_simp
    ring
  rw [he]
  field_simp

theorem across_five' (ha : 0 < a) (hs : s ∈ U) (ht : t ∈ U) :
    (t^2)⁻¹ * across a s t⁻¹ = rowFive a t s := by
  rw [← across_five ha ht hs, across_expanded (inv_pos.mpr ht.1) hs.1,
    across_expanded hs.1 (inv_pos.mpr ht.1), mul_comm t⁻¹ s, mul_comm (1+t⁻¹) (1+s),
    add_right_comm (s*t⁻¹) t⁻¹ s]
  simp only [and_comm]
  ring

theorem across_ten (hs : s ∈ U) (ht : t ∈ U) :
    (s^2)⁻¹ * ((t^2)⁻¹ * across a s⁻¹ t⁻¹) = rowTen a s t := by
  have sp := hs.1
  have tp := ht.1
  have sn := (one_lt_inv₀ sp).mpr hs.2
  have tn := (one_lt_inv₀ tp).mpr ht.2
  rw [across_expanded (inv_pos.mpr tp) (inv_pos.mpr sp), if_neg tn.not_gt, if_neg sn.not_gt,
    if_neg (fun h => sn.not_gt h.2), sub_zero, sub_zero, add_zero, rowTen]
  have he : (t⁻¹*s⁻¹+t⁻¹+s⁻¹+a)/((1+t⁻¹)*(1+s⁻¹)) =
      (1+s+t+a*s*t)/((1+s)*(1+t)) := by
    field_simp
    ring
  rw [he]
  field_simp

private theorem log_control {p q m b c : ℝ} (hm : 0 < m) (hp : m ≤ p) (hq : m ≤ q)
    (hb : 0 < b) (he : p - q = c * b) :
    |log (p/q) / b| ≤ |c| / m := by
  have aux : ∀ u v z : ℝ, m ≤ u → m ≤ v → u - v = z * b →
      log (u/v) ≤ |z| / m * b := by
    intro u v z hu hv h
    have hv' := hm.trans_le hv
    refine (log_le_sub_one_of_pos (div_pos (hm.trans_le hu) hv')).trans ?_
    rw [div_sub_one hv'.ne', h, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (le_abs_self _) hv'.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hm hv)) hb.le
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb, abs_le]
  refine ⟨neg_le.mp ?_, aux p q c hp hq he⟩
  rw [← log_inv, inv_div]
  simpa only [abs_neg] using aux q p (-c) hq hp (by rw [neg_mul, ← he, neg_sub])

theorem rowThree_abs (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    |rowThree a s t| ≤ |(a-1)/a^2| := by
  rw [← div_one |(a-1)/a^2|]
  exact log_control zero_lt_one (le_add_of_nonneg_right (by positivity))
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (mul_pos hs ht) (by field_simp; ring)

theorem rowFive_bound (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    |rowFive a s t| ≤ |1-a| / (1+a*s) := by
  exact log_control (by positivity) (by linarith [mul_pos hs ht])
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right ht.le)) (mul_pos hs ht) (by ring)

theorem rowTen_abs (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    |rowTen a s t| ≤ |a-1| := by
  rw [← div_one |a-1|]
  exact log_control zero_lt_one (by linarith [mul_pos (mul_pos ha hs) ht])
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hs.le)
      (le_add_of_nonneg_right ht.le)) (mul_pos hs ht) (by ring)

abbrev unitIntervalMeasure : Measure ℝ := volume.restrict U
abbrev squareMeasure := unitIntervalMeasure.prod unitIntervalMeasure

private theorem row_integrable {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hm : Measurable (Function.uncurry f))
    (hb : ∀ s t : ℝ, 0 < s → 0 < t → |f s t| ≤ C) :
    Integrable (Function.uncurry f) squareMeasure := by
  have hu : ∀ᵐ t ∂unitIntervalMeasure, t ∈ U := ae_restrict_mem measurableSet_Ioo
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (((Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hu).and
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hu)).mono fun v hv =>
      (Real.norm_eq_abs _).le.trans (hb _ _ hv.1.1 hv.2.1))

theorem rowThree_integrable (ha : 0 < a) :
    Integrable (Function.uncurry (rowThree a)) squareMeasure :=
  row_integrable (by unfold Function.uncurry rowThree; fun_prop)
    (fun _ _ hs ht => rowThree_abs ha hs ht)

theorem rowFive_integrable (ha : 0 < a) :
    Integrable (Function.uncurry (rowFive a)) squareMeasure :=
  row_integrable (C := |1-a|) (by unfold Function.uncurry rowFive; fun_prop)
    (fun _ _ hs ht => (rowFive_bound ha hs ht).trans
      (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (mul_pos ha hs).le)))

theorem rowTen_integrable (ha : 0 < a) :
    Integrable (Function.uncurry (rowTen a)) squareMeasure :=
  row_integrable (by unfold Function.uncurry rowTen; fun_prop)
    (fun _ _ hs ht => rowTen_abs ha hs ht)

private theorem low_fold (ha : 0 < a) (hs : s ∈ U) :
    (∫ t in Ioi (0 : ℝ), across a s t) =
      (∫ t in U, rowThree a s t) + (∫ t in U, rowFive a t s) := by
  rw [fold_inv (across_inner ha hs.1).1]
  exact congrArg₂ (· + ·)
    (setIntegral_congr_fun measurableSet_Ioo (fun _ ht => across_three ha hs ht))
    (setIntegral_congr_fun measurableSet_Ioo (fun _ ht => across_five' ha hs ht))

private theorem high_fold (ha : 0 < a) (hs : s ∈ U) :
    (s^2)⁻¹ * (∫ t in Ioi (0 : ℝ), across a s⁻¹ t) =
      (∫ t in U, rowFive a s t) + (∫ t in U, rowTen a s t) := by
  rw [fold_inv (across_inner ha (inv_pos.mpr hs.1)).1, mul_add,
    ← integral_const_mul, ← integral_const_mul]
  exact congrArg₂ (· + ·)
    (setIntegral_congr_fun measurableSet_Ioo (fun _ ht => across_five ha hs ht))
    (setIntegral_congr_fun measurableSet_Ioo (fun _ ht => across_ten hs ht))

theorem G_rows (ha : 0 < a) :
    G a = squareMean (rowThree a) + 2*squareMean (rowFive a) + squareMean (rowTen a) := by
  rw [G, fold_inv (across_outer_integrable ha),
    setIntegral_congr_fun measurableSet_Ioo (fun _ hs => low_fold ha hs),
    setIntegral_congr_fun measurableSet_Ioo (fun _ hs => high_fold ha hs)]
  erw [integral_add (rowThree_integrable ha).integral_prod_left
      (rowFive_integrable ha).integral_prod_right,
    integral_add (rowFive_integrable ha).integral_prod_left
      (rowTen_integrable ha).integral_prod_left,
    ← integral_integral_swap (rowFive_integrable ha)]
  simp only [squareMean, Function.uncurry, unitIntervalMeasure]
  ring

end
end LadderBox.Double
