module

public import MirrorPeriods.SunsetExtra.PowerLimit

/-!
# Transfer of a moment equivalent by comparing variables near one
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real

variable {n : ℕ} {U V : Angles n → ℝ} {a p C : ℝ}

/-- The moments of a real function of the walk angles. -/
def torusPower (U : Angles n → ℝ) (m : ℕ) := ∫ x, U x ^ m ∂torus n

/-- Two-sided first-order control in terms of a variable with known moments. -/
structure EdgeComparison (U V : Angles n → ℝ) (a : ℝ) : Prop where
  slope_pos : 0 < a
  continuous_left : Continuous U
  continuous_right : Continuous V
  left_nn : ∀ x, 0 ≤ U x
  right_nn : ∀ x, 0 ≤ V x
  right_le : ∀ x, V x ≤ 1
  gap : ∃ c : ℝ, 0 < c ∧ ∀ x, c * (1 - V x) ≤ 1 - U x
  lower : ∃ L : ℝ → ℝ, L 1 = 1 ∧ HasDerivAt L a 1 ∧
    ∀ᶠ t in 𝓝 (1:ℝ), ∀ x, V x = t → L t ≤ U x
  upper : ∃ H : ℝ → ℝ, H 1 = 1 ∧ HasDerivAt H a 1 ∧
    ∀ᶠ t in 𝓝 (1:ℝ), ∀ x, V x = t → U x ≤ H t

private theorem close_to_one {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (1:ℝ), P t) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t, r < t → t ≤ 1 → P t := by
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt zero_lt_one hl)
  exact ⟨r,(max_lt_iff.mp hr).1,hr',fun _ h₁ h₂ =>
    hs ⟨(max_lt_iff.mp hr).2.trans h₁,h₂.trans_lt hu⟩⟩

private theorem EdgeComparison.pow_lower (h : EdgeComparison U V a) {b : ℝ} (hb : a < b) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : Angles n) (m : ℕ),
      V x ^ ⌈b*m⌉₊ ≤ U x ^ m + q^m := by
  obtain ⟨L,hL,hL',he⟩ := h.lower
  have hp := h.slope_pos.trans hb
  have h₁ := compare_deriv_left (power_deriv_one b) hL' ((one_rpow _).trans hL.symm) hb
  obtain ⟨r,hr,hr',hs⟩ := close_to_one (h₁.and he)
  refine ⟨r^b,rpow_pos_of_pos hr b,rpow_lt_one hr.le hr' hp,?_⟩
  intro x m
  have hv := h.right_nn x
  have hle := h.right_le x
  have hpow : V x ^ ⌈b*m⌉₊ ≤ (V x ^ b)^m := by
    rw [← rpow_natCast,← rpow_mul_natCast hv]
    apply rpow_le_rpow_of_exponent_ge_of_imp hv hle (Nat.le_ceil _)
    intro _ he
    exact le_antisymm ((Nat.le_ceil _).trans_eq he) (by positivity)
  apply hpow.trans
  by_cases hx : r < V x
  · obtain ⟨hlo,hup⟩ := hs _ hx hle
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (rpow_nonneg hv b)
      ((hlo hle).trans (hup x rfl)) _) (by positivity)
  exact le_add_of_nonneg_of_le (pow_nonneg (h.left_nn x) _)
    (pow_le_pow_left₀ (rpow_nonneg hv b) (rpow_le_rpow hv (le_of_not_gt hx) hp.le) _)

private theorem EdgeComparison.pow_upper (h : EdgeComparison U V a) {b : ℝ}
    (hb : 0 < b) (ha : b < a) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : Angles n) (m : ℕ),
      U x ^ m ≤ V x ^ ⌊b*m⌋₊ + q^m := by
  obtain ⟨H,hH,hH',he⟩ := h.upper
  have h₁ := compare_deriv_left hH' (power_deriv_one b) (hH.trans (one_rpow _).symm) ha
  obtain ⟨r,hr,hr',hs⟩ := close_to_one (h₁.and he)
  obtain ⟨c,hc,hgap⟩ := h.gap
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt zero_lt_one
    (sub_lt_self 1 (mul_pos hc (sub_pos.mpr hr'))))
  refine ⟨q,(max_lt_iff.mp hq).1,hq',?_⟩
  intro x m
  have hv := h.right_nn x
  have hle := h.right_le x
  by_cases hx : r < V x
  · obtain ⟨hlo,hup⟩ := hs _ hx hle
    refine le_add_of_le_of_nonneg ?_ (pow_nonneg (max_lt_iff.mp hq).1.le _)
    apply (pow_le_pow_left₀ (h.left_nn x) ((hup x rfl).trans (hlo hle)) m).trans
    rw [← rpow_mul_natCast hv,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge (hr.trans hx) hle (Nat.floor_le (by positivity))
  refine le_add_of_nonneg_of_le (pow_nonneg hv _) (pow_le_pow_left₀ (h.left_nn x) ?_ _)
  apply le_trans _ (max_lt_iff.mp hq).2.le
  linarith only [hgap x,mul_le_mul_of_nonneg_left (le_of_not_gt hx) hc.le]

private theorem torusPower_le (hU : Continuous U) (hV : Continuous V)
    {q : ℝ} {m k : ℕ} (h : ∀ x, U x ^ m ≤ V x ^ k + q) :
    torusPower U m ≤ torusPower V k + q := by
  have hi := integral_mono (int_torus (hU.pow m))
    ((int_torus (hV.pow k)).add (integrable_const q)) h
  simpa only [torusPower,Pi.add_apply,integral_add (int_torus (show Continuous (fun x => V x ^ k) from hV.pow k))
    (integrable_const q),integral_const,probReal_univ,one_smul,Pi.pow_apply] using! hi

theorem EdgeComparison.transfer (h : EdgeComparison U V a)
    (hv : PowerLimit (torusPower V) p C) :
    PowerLimit (torusPower U) p (C / a^p) := by
  have hp := h.slope_pos
  have hc : ContinuousAt (fun b : ℝ => C / b^p) a :=
    continuousAt_const.div (continuousAt_id.rpow_const (Or.inl hp.ne'))
      (rpow_pos_of_pos hp _).ne'
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have h₁ := hc.tendsto.eventually (lt_mem_nhds hl)
    obtain ⟨r,s,⟨hr,hs⟩,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp h₁
    obtain ⟨b,hb,hb'⟩ := exists_between hs
    have hc' : l < C/b^p := H ⟨hr.trans hb,hb'⟩
    obtain ⟨q,hq,hq',hh⟩ := h.pow_lower hb
    have hV := hv.ceil (hp.trans hb)
    have hq₀ := geometric_powerLimit hq hq' p
    unfold PowerLimit at hV hq₀
    have ht := hV.sub hq₀
    rw [sub_zero] at ht
    filter_upwards [ht.eventually (lt_mem_nhds hc')] with m hm
    have hle := torusPower_le h.continuous_right h.continuous_left (fun x => hh x m)
    apply lt_of_lt_of_le hm
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hle) (by positivity)
  intro l hl
  have h₁ := hc.tendsto.eventually (gt_mem_nhds hl)
  obtain ⟨r,s,⟨hr,hs⟩,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp h₁
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hp hr)
  have hc' : C/b^p < l := H ⟨(max_lt_iff.mp hb).2,hb'.trans hs⟩
  obtain ⟨q,hq,hq',hh⟩ := h.pow_upper (max_lt_iff.mp hb).1 hb'
  have hV := hv.floor (max_lt_iff.mp hb).1
  have hq₀ := geometric_powerLimit hq hq' p
  unfold PowerLimit at hV hq₀
  have ht := hV.add hq₀
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hc')] with m hm
  have hle := torusPower_le h.continuous_left h.continuous_right (fun x => hh x m)
  apply lt_of_le_of_lt _ hm
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end MirrorPeriods.Sunset
