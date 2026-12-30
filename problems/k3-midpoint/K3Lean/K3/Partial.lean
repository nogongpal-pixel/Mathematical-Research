import K3.Chart
import K3.InverseStrip
import K3.Squeeze

/-! The partial Legendre transform at the actual limiting midpoint.
We differentiate directly by the two support inequalities. -/
open Set
noncomputable section
namespace K3.Partial
open Chart

theorem slopes : Slope v where
  cont := v_cont
  zero _ h := v_zero ⟨h,J_zero⟩
  inc := by
    intro u hu s hs r hr hlt
    have hne : (u,s) ≠ (u,r) := by simp [hlt.ne]
    have A := support ⟨hu,hs⟩ ⟨hu,hr⟩ hne
    have B := support ⟨hu,hr⟩ ⟨hu,hs⟩ hne.symm
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hlt.le)
    linarith only [A,B]

def width : ℝ := slopes.width
def S := inv v
def W (u w : ℝ) := F u (S u w) - S u w * w
def normal (u w : ℝ) := a u (S u w)

theorem width_pos : 0 < width := slopes.pos

variable {u w s r t : ℝ}

theorem solve (hu : u ∈ I) (hw : w ∈ band width) : v u (S u w) = w := slopes.right hu hw

theorem valid (hu : u ∈ I) (w : ℝ) : good u (S u w) := ⟨hu,inv_mem _ _ _⟩

theorem S_cont : ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2) (I ×ˢ band width) :=
  slopes.inverse_cont

theorem normal_cont : ContinuousOn (fun p : ℝ × ℝ => normal p.1 p.2) (I ×ˢ band width) :=
  by
    have h := a_cont.comp_continuousOn (continuous_fst.continuousOn.prodMk S_cont)
    simpa only [Function.comp_def, normal] using h

theorem W_cont : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (I ×ˢ band width) :=
  (F_cont.comp_continuousOn (continuous_fst.continuousOn.prodMk S_cont)).sub
    (S_cont.mul continuous_snd.continuousOn)

theorem weak_support (h : good u s) (h' : good t r) :
    F u s + v u s*(r-s) + a u s*(t-u) ≤ F t r := by
  by_cases he : (u,s) = (t,r)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp
  exact (support h h' he).le

theorem minimum (hu : u ∈ I) (hw : w ∈ band width) (hs : s ∈ J) :
    W u w ≤ F u s - s * w := by
  have h := weak_support (valid hu w) (show good u s from ⟨hu,hs⟩)
  rw [solve hu hw] at h
  unfold W
  linarith only [h]

theorem normal_lower (hu : u ∈ I) (ht : t ∈ I) (hw : w ∈ band width) :
    normal u w * (t-u) ≤ W t w - W u w := by
  have h := weak_support (valid hu w) (valid ht w)
  rw [solve hu hw] at h
  unfold normal W
  linarith only [h]

theorem tangent_upper (hu : u ∈ I) (_hw : w ∈ band width) (hr : r ∈ band width) :
    W u r - W u w ≤ -S u w * (r-w) := by
  have h := minimum hu hr (valid hu w).2
  unfold W at *
  linarith only [h]

theorem W_u_within (hu : u ∈ I) (hw : w ∈ band width) :
    HasDerivWithinAt (fun t => W t w) (normal u w) I u := by
  have hc : ContinuousOn (fun t => normal t w) I :=
    by
      have hc : ContinuousOn (fun t => (t,w)) I :=
        (continuous_id.prodMk continuous_const).continuousOn
      have h := normal_cont.comp hc (fun t ht => ⟨ht,hw⟩)
      simpa only [Function.comp_def] using h
  apply Squeeze.from_bounds (d := fun t => normal t w) (hc u hu)
  intro t ht
  exact ⟨normal_lower hu ht hw, by linarith only [normal_lower ht hu hw]⟩

theorem W_v_within (hu : u ∈ I) (hw : w ∈ band width) :
    HasDerivWithinAt (W u) (-S u w) (band width) w := by
  have hc : ContinuousOn (fun r => -S u r) (band width) :=
    (S_cont.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun r hr => ⟨hu,hr⟩)).neg
  apply Squeeze.from_reverse (d := fun r => -S u r) (hc w hw)
  intro r hr
  exact ⟨by linarith only [tangent_upper hu hr hw], tangent_upper hu hw hr⟩

theorem W_u (hu : u ∈ Ioo (0:ℝ) (1/8)) (hw : w ∈ band width) :
    HasDerivAt (fun t => W t w) (normal u w) u :=
  Squeeze.of_inside hu (W_u_within (Ioo_subset_Icc_self hu) hw)

theorem W_v (hu : u ∈ I) (hw : w ∈ Ioo (-width) width) :
    HasDerivAt (W u) (-S u w) w :=
  Squeeze.of_inside hw (W_v_within hu (Ioo_subset_Icc_self hw))

theorem W_boundary (hw : w ∈ band width) :
    HasDerivWithinAt (fun t => W t w) |w| (Ici 0) 0 := by
  have h := Squeeze.of_right (by norm_num : (0:ℝ) < 1/8) (W_u_within I_zero hw)
  rwa [normal,kink (valid I_zero _),solve I_zero hw] at h

theorem W_origin : W 0 0 = limitWeight / 2 := by
  have h : (0:ℝ) ∈ band width := ⟨neg_nonpos.mpr width_pos.le,width_pos.le⟩
  have e : S 0 0 = 0 := (slopes.inc _ I_zero).injOn (valid I_zero 0).2 J_zero
    ((solve I_zero h).trans (v_zero good_zero).symm)
  rw [W,e,F_zero,mul_zero,sub_zero]

end K3.Partial
