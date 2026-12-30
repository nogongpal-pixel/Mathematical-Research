import K3.Partial

/-! Monotonicity and one-dimensional continuity on the mixed rectangle. -/
open Set
noncomputable section
namespace K3.Partial
open Chart

variable {u t w r s : ℝ}

theorem band_zero : 0 ∈ band width :=
  ⟨neg_nonpos.mpr width_pos.le,width_pos.le⟩

theorem normal_mono (hw : w ∈ band width) : MonotoneOn (fun u => normal u w) I := by
  intro x hx y hy h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  linarith only [normal_lower hx hy hw, normal_lower hy hx hw]

theorem inv_mono (hu : u ∈ I) : MonotoneOn (S u) (band width) := by
  intro w hw r hr h
  exact ((slopes.inc _ hu).le_iff_le (valid hu w).2 (valid hu r).2).mp
    (by rw [solve hu hw,solve hu hr]; exact h)

theorem inv_zero (hu : u ∈ I) : S u 0 = 0 :=
  (slopes.inc _ hu).injOn (valid hu 0).2 J_zero
    ((solve hu band_zero).trans (v_zero ⟨hu,J_zero⟩).symm)

theorem inv_nonneg (hu : u ∈ I) (hw : w ∈ band width) (hw0 : 0 ≤ w) :
    0 ≤ S u w := (inv_zero hu).symm.le.trans (inv_mono hu band_zero hw hw0)

theorem fixed_slope {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (I ×ˢ band width))
    (hw : w ∈ band width) : ContinuousOn (fun u => f u w) I := by
  have hc : ContinuousOn (fun t => (t,w)) I := (continuous_id.prodMk continuous_const).continuousOn
  exact hf.comp hc (fun _ ht => ⟨ht,hw⟩)

theorem fixed_row {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (I ×ˢ band width))
    (hu : u ∈ I) : ContinuousOn (f u) (band width) := by
  have hc : ContinuousOn (fun t => (u,t)) (band width) :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact hf.comp hc (fun _ ht => ⟨hu,ht⟩)

theorem I_sub (hu : u ∈ I) (ht : t ∈ I) : Icc u t ⊆ I :=
  Icc_subset_Icc hu.1 ht.2

theorem band_sub (hw : w ∈ band width) (hr : r ∈ band width) :
    Icc w r ⊆ band width := Icc_subset_Icc hw.1 hr.2

theorem interval_S (hu : u ∈ I) (hw : w ∈ band width) (hr : r ∈ band width)
    (h : w ≤ r) :
    S u '' Icc w r = Icc (S u w) (S u r) := by
  have hb := band_sub hw hr
  refine Subset.antisymm ?_ (intermediate_value_Icc h ((fixed_row S_cont hu).mono hb))
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨inv_mono hu hw (hb hz) hz.1,inv_mono hu (hb hz) hr hz.2⟩

theorem interval_normal (hu : u ∈ I) (ht : t ∈ I) (hw : w ∈ band width)
    (h : u ≤ t) :
    (fun z => normal z w) '' Icc u t = Icc (normal u w) (normal t w) := by
  have hb := I_sub hu ht
  refine Subset.antisymm ?_ (intermediate_value_Icc h ((fixed_slope normal_cont hw).mono hb))
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨normal_mono hw hu (hb hz) hz.1,normal_mono hw (hb hz) ht hz.2⟩

end K3.Partial
