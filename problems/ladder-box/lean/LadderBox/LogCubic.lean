import LadderBox.ScalarZeta
import LadderBox.DoubleBoundary
import Mathlib.Tactic.LinearCombination

open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace LadderBox.Scalar

local notation "U" => Ioo (0 : ℝ) 1
local notation "C" => Icc (0 : ℝ) 1
local notation "Z" => Sector.zetaNat 3

private theorem log_sq_cont : ContinuousOn (fun t : ℝ => log t ^ 2 * t) C := by
  refine ((Double.log_rpow_cont (x := 1) (show (0 : ℝ) < 1/2 by norm_num)).pow 2).congr ?_
  intro t ht
  norm_num [mul_pow, ← Real.rpow_mul_natCast ht.1]

private lemma I_le {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : I t ≤ (2 - log t) * t := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le (integrable_I ht.1)
    ((intervalIntegrable_const (c := (1 : ℝ))).sub intervalIntegral.intervalIntegrable_log')
    (fun _ hu => kernel_le hu.1 (lt_of_lt_of_le hu.2 ht.2))
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_log', integral_log_from_zero, intervalIntegral.integral_const,
    smul_eq_mul] at h
  exact h.trans_eq (by ring)

private theorem I_log_cont : ContinuousOn (fun t => I t * -log t) C := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hp
  · have hc := log_sq_cont.sub (continuousOn_const (c := (2 : ℝ)).mul continuous_mul_log.continuousOn)
    have he : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
    have h0 : Tendsto (fun y => log y ^ 2 * y - 2 * (y * log y)) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using (hc 0 ht).mono_of_mem_nhdsWithin
        (show C ∈ 𝓝[>] (0 : ℝ) from mem_of_superset he Ioc_subset_Icc_self)
    refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    simp only [ContinuousWithinAt, log_zero, neg_zero, mul_zero]
    exact squeeze_zero'
      (he.mono fun y hy => mul_nonneg (I_nonneg hy.1) (neg_nonneg.mpr (log_nonpos hy.1.le hy.2)))
      (he.mono fun y hy => (mul_le_mul_of_nonneg_right (I_le hy)
        (neg_nonneg.mpr (log_nonpos hy.1.le hy.2))).trans_eq (by ring)) h0
  · exact ((deriv_I hp).continuousAt.mul (continuousAt_log hp.ne').neg).continuousWithinAt

private theorem der_main {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun x => T x + I x * -log x) (log t ^ 2 / (1-t)) t := by
  convert (deriv_T ht.1).add ((deriv_I ht.1).mul (hasDerivAt_log ht.1.ne').neg) using 1
  rw [f_eq ht.1, if_neg ht.2.ne, Pi.neg_apply, ← neg_sub 1 t]
  field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']
  ring

private theorem main_cont : ContinuousOn (fun t => T t + I t * -log t) C :=
  (show ContinuousOn T C by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval'
      (integrable_T zero_lt_one) left_mem_uIcc).add I_log_cont

private theorem int_K : IntegrableOn (fun t => log t ^ 2 / (1-t)) U :=
  (intervalIntegral.integrableOn_deriv_of_nonneg main_cont (fun _ ht => der_main ht)
    (fun _ ht => div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2.le))).mono_set Ioo_subset_Ioc_self

theorem integral_log_square_over_one_sub :
    (∫ t in U, log t ^ 2 / (1-t)) = 2 * Z := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one main_cont
    (fun _ ht => der_main ht)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr int_K))
  simpa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    T_one_zeta, show T 0 = 0 by simp [T]] using hf

private def Val (f : ℝ → ℝ) (a : ℝ) : Prop := IntegrableOn f U ∧ (∫ x in U, f x) = a

private theorem Val.change {f g : ℝ → ℝ} {a : ℝ} (h : Val f a)
    (he : ∀ x ∈ U, g x = f x) : Val g a :=
  ⟨h.1.congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioo,
    (setIntegral_congr_fun measurableSet_Ioo he).trans h.2⟩

private theorem Val.combine {f g : ℝ → ℝ} {a b : ℝ} (h : Val f a) (k : Val g b)
    (c d : ℝ) : Val (fun x => c * f x + d * g x) (c * a + d * b) :=
  ⟨(h.1.integrable.const_mul c).add (k.1.integrable.const_mul d),
    by rw [integral_add (h.1.integrable.const_mul c) (k.1.integrable.const_mul d),
      integral_const_mul, integral_const_mul, h.2, k.2]⟩

private theorem Val.transport {f : ℝ → ℝ} {a : ℝ} (h : Val f a)
    {u v : ℝ → ℝ} (he : u '' U = U) (hi : InjOn u U)
    (hd : ∀ t ∈ U, HasDerivWithinAt u (v t) U t) :
    Val (fun t => |v t| * f (u t)) a := by
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi f
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi f
  simp only [he, smul_eq_mul] at h1 h2
  exact ⟨h1.mp h.1, h2.symm.trans h.2⟩

private theorem Val.square {f : ℝ → ℝ} {a : ℝ} (h : Val f a) :
    Val (fun t => |2*t| * f (t^2)) a := by
  have hs : (fun y : ℝ => y ^ 2) '' U = U := by
    refine Subset.antisymm (Set.image_subset_iff.mpr (fun y hy => ⟨pow_pos hy.1 2, ?_⟩))
      (fun t ht => ⟨√t, ⟨Real.sqrt_pos_of_pos ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩)
    · exact (sq_lt_one_iff_abs_lt_one y).mpr ((abs_of_pos hy.1).trans_lt hy.2)
    · exact (le_abs_self _).trans_lt ((sq_lt_one_iff_abs_lt_one _).mp
        ((Real.sq_sqrt ht.1.le).trans_lt ht.2))
  exact h.transport hs (fun _ hx _ hy => (sq_eq_sq₀ hx.1.le hy.1.le).mp)
    (fun y _ => by simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt (s := U))

private theorem Val.scale {f : ℝ → ℝ} {a : ℝ} (h : Val f a)
    (c : ℝ) : Val (fun x => c * f x) (c * a) :=
  ⟨h.1.integrable.const_mul c, by rw [integral_const_mul, h.2]⟩

private theorem baseVal : Val (fun t => log t ^ 2 / (1-t)) (2*Z) :=
  ⟨int_K, integral_log_square_over_one_sub⟩

private theorem minusVal : Val (fun t => log (1-t) ^ 2 / t) (2*Z) := by
  have inv : ∀ t ∈ U, 1-t ∈ U := fun t ht =>
    ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  have hs : (fun t : ℝ => 1-t) '' U = U :=
    Subset.antisymm (Set.image_subset_iff.mpr inv) (fun t ht =>
      ⟨1-t, inv t ht, sub_sub_cancel _ _⟩)
  have h := baseVal.transport hs (fun _ _ _ _ he => sub_right_inj.mp he)
    (v := fun _ => -1) (fun t _ => ((hasDerivAt_id' t).const_sub _).hasDerivWithinAt)
  simpa using h

private theorem oddVal : Val (fun t => 2 * log t ^ 2 / (1-t^2)) (7*Z/2) := by
  have h := baseVal.combine baseVal.square 2 (-1/4)
  rw [show 7*Z/2 = 2*(2*Z)+(-1/4)*(2*Z) by ring]
  refine h.change fun t ht => ?_
  have h2 : 0 < 1-t^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one t).mpr
    ((abs_of_pos ht.1).trans_lt ht.2))
  rw [abs_of_pos (mul_pos two_pos ht.1), log_pow]
  norm_num
  field_simp [h2.ne', (sub_pos.mpr ht.2).ne']
  ring

private theorem ratioVal :
    Val (fun t => (log (1-t) - log (1+t)) ^ 2 / t) (7*Z/2) := by
  let r : ℝ → ℝ := fun t => (1-t)/(1+t)
  have inv : ∀ t ∈ U, r t ∈ U := fun t ht =>
    ⟨div_pos (sub_pos.mpr ht.2) (add_pos zero_lt_one ht.1),
      (div_lt_one (add_pos zero_lt_one ht.1)).mpr (by linarith [ht.1])⟩
  have r2 : ∀ t ∈ U, r (r t) = t := by
    intro t ht
    have hp := add_pos zero_lt_one ht.1
    have hp' := add_pos zero_lt_one (inv t ht).1
    change (1-r t)/(1+r t) = t
    rw [div_eq_iff hp'.ne']
    dsimp [r]
    field_simp
    ring
  have hs : r '' U = U :=
    Subset.antisymm (Set.image_subset_iff.mpr inv) (fun t ht => ⟨r t, inv t ht, r2 t ht⟩)
  have hi : InjOn r U := fun x hx y hy h =>
    (r2 x hx).symm.trans ((congrArg r h).trans (r2 y hy))
  have hd : ∀ t ∈ U, HasDerivWithinAt r (-(2/(1+t)^2)) U t := by
    intro t ht
    have h := (((hasDerivAt_id' t).const_sub 1).div
      ((hasDerivAt_id' t).const_add 1) (add_pos zero_lt_one ht.1).ne')
    convert h.hasDerivWithinAt using 1
    ring
  refine (oddVal.transport hs hi hd).change fun t ht => ?_
  have hp := add_pos zero_lt_one ht.1
  have hlog : log (r t) = log (1-t) - log (1+t) := log_div (sub_pos.mpr ht.2).ne' hp.ne'
  rw [abs_neg, abs_of_pos (by positivity), hlog]
  have h2 : 1-(r t)^2 = 4*t/(1+t)^2 := by
    dsimp [r]
    field_simp
    ring
  rw [h2]
  field_simp [ht.1.ne']
  ring

private theorem plusVal : Val (fun t => log (1+t) ^ 2 / t) (Z/4) := by
  have h := (minusVal.square.combine ratioVal (1/4) (1/2)).combine minusVal 1 (-1)
  rw [show Z/4 = 1*(1/4*(2*Z) + 1/2*(7*Z/2)) + -1*(2*Z) by ring]
  refine h.change fun t ht => ?_
  rw [abs_of_pos (mul_pos two_pos ht.1), show 1 - t ^ 2 = (1+t)*(1-t) by ring,
    log_mul (add_pos zero_lt_one ht.1).ne' (sub_pos.mpr ht.2).ne']
  field_simp [ht.1.ne']
  ring

theorem integral_log_plus_square :
    (∫ t in Ioo (0 : ℝ) 1, log (1+t) ^ 2 / t) = Sector.zetaNat 3 / 4 :=
  plusVal.2

theorem integrable_log_plus_square :
    IntegrableOn (fun t => log (1+t)^2 / t) (Ioo (0 : ℝ) 1) := plusVal.1


private theorem evenVal : Val (fun t => log t ^ 2 / (1+t)) (3*Z/2) := by
  rw [show 3*Z/2 = 1*(7*Z/2)+(-1)*(2*Z) by ring]
  refine (oddVal.combine baseVal 1 (-1)).change fun t ht => ?_
  rw [show 1-t^2=(1+t)*(1-t) by ring]
  have hp : 0 < 1+t := add_pos zero_lt_one ht.1
  field_simp [hp.ne', (sub_pos.mpr ht.2).ne']
  ring

private theorem log_sq_plus_cont : ContinuousOn (fun t => log t ^ 2 * log (1+t)) C := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hp
  · have he : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
    have h0 : Tendsto (fun y => log y ^ 2 * y) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using (log_sq_cont 0 ht).mono_of_mem_nhdsWithin
        (show C ∈ 𝓝[>] (0 : ℝ) from mem_of_superset he Ioc_subset_Icc_self)
    refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    simp only [ContinuousWithinAt, log_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact squeeze_zero'
      (he.mono fun y hy => mul_nonneg (sq_nonneg _) (log_nonneg (by linarith [hy.1])))
      (he.mono fun y hy => mul_le_mul_of_nonneg_left
        ((log_le_sub_one_of_pos (add_pos zero_lt_one hy.1)).trans_eq (by ring)) (sq_nonneg _)) h0
  · exact ((continuousAt_log hp.ne').pow 2 |>.mul
      ((continuousAt_log (add_pos zero_lt_one hp).ne').comp
        (continuousAt_const.add continuousAt_id))).continuousWithinAt

private def mixedLog (t : ℝ) := -log t * log (1+t) / t

private theorem mixedLog_int : IntervalIntegrable mixedLog volume 0 1 := by
  refine (intervalIntegral.intervalIntegrable_log'.neg).mono_fun' ?_ ?_
  all_goals rw [uIoc_of_le zero_le_one]
  · exact (show Measurable mixedLog by unfold mixedLog; fun_prop).aestronglyMeasurable
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
  have hp := neg_nonneg.mpr (log_nonpos ht.1.le ht.2)
  have hb : 0 ≤ log (1+t) := log_nonneg (by linarith [ht.1])
  change ‖-log t * log (1+t) / t‖ ≤ -log t
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hp hb) ht.1.le), div_le_iff₀ ht.1]
  exact mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (add_pos zero_lt_one ht.1)).trans_eq (by ring)) hp

private theorem mixed_der {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun y => log y ^ 2 * log (1+y))
      (log t ^ 2 / (1+t) - 2*mixedLog t) t := by
  have hp := add_pos zero_lt_one ht.1
  convert ((hasDerivAt_log ht.1.ne').pow 2).mul
    (((hasDerivAt_id' t).const_add 1).log hp.ne') using 1
  norm_num [mixedLog]
  field_simp [ht.1.ne']
  ring

theorem integral_mixed_log :
    (∫ t in Ioo (0 : ℝ) 1, -log t * log (1+t) / t) = 3 * Sector.zetaNat 3 / 4 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr evenVal.1)
  have hm := mixedLog_int.const_mul 2
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    log_sq_plus_cont (fun _ ht => mixed_der ht) (hi.sub hm)
  rw [intervalIntegral.integral_sub hi hm, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, evenVal.2] at hf
  simp only [log_one, log_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at hf
  change (∫ t in U, mixedLog t) = 3*Z/4
  linarith


private theorem productLimit :
    Tendsto (fun y : ℝ => log y * log (1-y)) (𝓝[>] 0) (𝓝 0) := by
  have hl := (((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num)).tendsto_slope_zero
  have h : Tendsto (fun y : ℝ => y⁻¹ * log (1-y)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [smul_eq_mul] using (hl.mono_left (nhdsGT_le_nhdsNE 0))
  have hm := (continuous_mul_log.tendsto (0 : ℝ)).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have ht := hm.mul h
  simp only [zero_mul] at ht
  exact ht.congr' ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).mono
    fun y hy => by field_simp)

private theorem reflection {t : ℝ} (ht : t ∈ U) :
    I t + I (1-t) - I 1 = log t * log (1-t) := by
  let F (y : ℝ) := I y + I (1-y) - log y * log (1-y)
  have hd (y : ℝ) (hy : y ∈ U) : HasDerivAt F 0 y := by
    have hp := sub_pos.mpr hy.2
    have hh := (hasDerivAt_id' y).const_sub 1
    convert ((deriv_I hy.1).add ((deriv_I hp).comp y hh)).sub
      ((hasDerivAt_log hy.1.ne').mul (hh.log hp.ne')) using 1
    rw [f_eq hy.1, if_neg hy.2.ne, f_eq hp, if_neg (sub_lt_self 1 hy.1).ne]
    simp only [sub_right_comm (1:ℝ) y 1, sub_self, zero_sub]
    field_simp [hy.1.ne', hp.ne', (sub_neg.mpr hy.2).ne]
    ring
  have he : F =ᶠ[𝓝[>] 0] fun _ => F t :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).mono fun y hy =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hd z hz).deriv) hy ht
  have hi : ContinuousOn I C := by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval'
      (integrable_I zero_lt_one) left_mem_uIcc
  have hi0 := (hi 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    (show C ∈ 𝓝[>] (0:ℝ) from mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)
  have hi1 : ContinuousAt (fun y : ℝ => I (1-y)) 0 := by
    exact (deriv_I (x := 1-0) (by norm_num)).continuousAt.comp (by fun_prop)
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (I 1)) := by
    simpa [show I 0 = 0 by simp [I]] using
      (hi0.add (hi1.continuousWithinAt (s := Ioi (0:ℝ)))).tendsto.sub productLimit
  have e := tendsto_nhds_unique hF (tendsto_const_nhds.congr' he.symm)
  unfold F at e
  linarith

/-- Reflection combines the two scalar entries left after integrating the
random-ratio gap in rows 9 and 11. -/
theorem paired_reflection :
    (∫ v in Ioo (0 : ℝ) 1,
      (I (v/(1+v)) + I (1/(1+v)) - I 1)/v) = Sector.zetaNat 3 := by
  have hm : IntegrableOn mixedLog U :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      mixedLog_int).mono_set Ioo_subset_Ioc_self
  have he : (∫ v in U, log (1+v)^2/v + mixedLog v) = Z := by
    rw [integral_add integrable_log_plus_square hm, integral_log_plus_square]
    have h : (∫ v in U, mixedLog v) = 3 * Z / 4 := integral_mixed_log
    rw [h]
    ring
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo ?_) he
  intro v hv
  have hp := add_pos zero_lt_one hv.1
  have ht : v/(1+v) ∈ U :=
    ⟨div_pos hv.1 hp, (div_lt_one hp).mpr (by linarith)⟩
  have hc := reflection ht
  rw [show 1-v/(1+v)=1/(1+v) by field_simp; ring] at hc
  dsimp only
  rw [hc, log_div hv.1.ne' hp.ne', log_div one_ne_zero hp.ne', log_one, mixedLog]
  ring

end LadderBox.Scalar
end
