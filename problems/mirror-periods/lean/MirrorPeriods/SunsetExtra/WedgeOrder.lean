module

public import MirrorPeriods.SunsetExtra.LogJet

/-!
# Power estimates at the corner
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Metric Asymptotics

/-- A uniform power bound as the point approaches 1 through the enlarged disk. -/
def WedgeOrder (c : ℝ) (f : ℂ → ℂ) (p : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝[wedge c] (1:ℂ), ‖f v‖ ≤ C * ‖v-1‖^p

variable {c p q : ℝ} {f g : ℂ → ℂ} {a : ℂ}

theorem wedge_ne {v : ℂ} (hv : v ∈ wedge c) : v ≠ 1 := by
  exact fun h => one_off_wedge _ (h ▸ hv)

theorem tip_continuous (c : ℝ) :
    Tendsto (fun v : ℂ => ‖v-1‖) (𝓝[wedge c] 1) (𝓝 0) := by
  simpa using (((tendsto_id : Tendsto id (𝓝 (1:ℂ)) (𝓝 1)).sub
    (tendsto_const_nhds (x := (1:ℂ)))).norm.mono_left (nhdsWithin_le_nhds (s := wedge c)))

theorem tip_pow (c : ℝ) (hp : 0 < p) :
    Tendsto (fun v : ℂ => ‖v-1‖^p) (𝓝[wedge c] 1) (𝓝 0) := by
  simpa only [Real.zero_rpow hp.ne'] using (tip_continuous c).rpow_const (Or.inr hp.le)

theorem WedgeOrder.congr (h : WedgeOrder c f p) (he : ∀ᶠ v in 𝓝[wedge c] 1, f v = g v) :
    WedgeOrder c g p := by
  obtain ⟨C,hC,hs⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,he] with v hv he'
  rwa [← he']

theorem WedgeOrder.add (hf : WedgeOrder c f p) (hg : WedgeOrder c g p) :
    WedgeOrder c (fun v => f v + g v) p := by
  obtain ⟨C,hC,hs⟩ := hf
  obtain ⟨D,hD,ht⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hs,ht] with v hv hv'
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hv hv')

theorem WedgeOrder.neg (hf : WedgeOrder c f p) :
    WedgeOrder c (fun v => -f v) p := by
  simpa only [WedgeOrder,norm_neg] using hf

theorem WedgeOrder.sub (hf : WedgeOrder c f p) (hg : WedgeOrder c g p) :
    WedgeOrder c (fun v => f v - g v) p := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem WedgeOrder.mul (hf : WedgeOrder c f p) (hg : WedgeOrder c g q) :
    WedgeOrder c (fun v => f v * g v) (p+q) := by
  obtain ⟨C,hC,hs⟩ := hf
  obtain ⟨D,hD,ht⟩ := hg
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hs,ht,self_mem_nhdsWithin] with v hv hv' hw
  rw [norm_mul,Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr (wedge_ne hw))),
    mul_mul_mul_comm]
  exact mul_le_mul hv hv' (norm_nonneg _) (by positivity)

theorem WedgeOrder.const_mul (hf : WedgeOrder c f p) (a : ℂ) :
    WedgeOrder c (fun v => a * f v) p := by
  obtain ⟨C,hC,hs⟩ := hf
  refine ⟨‖a‖*C,by positivity,?_⟩
  filter_upwards [hs] with v hv
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

theorem WedgeOrder.mono (hf : WedgeOrder c f p) (hq : q ≤ p) : WedgeOrder c f q := by
  obtain ⟨C,hC,hs⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,self_mem_nhdsWithin,(tip_continuous c).eventually (gt_mem_nhds zero_lt_one)]
    with v hv hw hl
  exact hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
    (norm_pos_iff.mpr (sub_ne_zero.mpr (wedge_ne hw))) (le_of_lt hl) hq) hC)

theorem WedgeOrder.isLittleO (hf : WedgeOrder c f p) (hq : q < p) :
    f =o[𝓝[wedge c] (1:ℂ)] (fun v => ‖v-1‖^q) := by
  obtain ⟨C,hC,hs⟩ := hf
  apply IsLittleO.of_bound
  intro ε hε
  have ht := (tip_pow c (sub_pos.mpr hq)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [hs,self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hε)] with v hv hw hl
  apply hv.trans
  rw [Real.norm_of_nonneg (by positivity),show p = (p-q)+q by ring,
    Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr (wedge_ne hw))),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hl) (by positivity)

theorem WedgeOrder.tendsto (hf : WedgeOrder c f p) (hp : 0 < p) :
    Tendsto f (𝓝[wedge c] 1) (𝓝 0) := by
  obtain ⟨C,hC,hs⟩ := hf
  have ht := (tip_pow c hp).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero_norm' hs ht

theorem WedgeOrder.id (c : ℝ) :
    WedgeOrder c (fun v => v-1) 1 := by
  exact ⟨1,zero_le_one,Eventually.of_forall fun _ => by simp⟩

theorem WedgeOrder.sub_tendsto (hf : WedgeOrder c (fun v => f v - a) p) (hp : 0 < p) :
    Tendsto f (𝓝[wedge c] 1) (𝓝 a) := by
  simpa only [sub_add_cancel,zero_add] using (hf.tendsto hp).add_const a

theorem WedgeOrder.zero (c p : ℝ) :
    WedgeOrder c (fun _ => 0) p := by
  exact ⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩

theorem WedgeOrder.analytic_comp {x y : ℂ → ℂ}
    (hf : AnalyticAt ℂ f a) (hx : Tendsto x (𝓝[wedge c] 1) (𝓝 a))
    (hy : Tendsto y (𝓝[wedge c] 1) (𝓝 a)) (hxy : WedgeOrder c (fun v => x v - y v) p) :
    WedgeOrder c (fun v => f (x v) - f (y v)) p := by
  obtain ⟨C,hC,hs⟩ := hxy
  obtain ⟨K,S,hS,hk⟩ := hf.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨K * C,by positivity,?_⟩
  filter_upwards [hs,hx hS,hy hS] with v hv hvx hvy
  rw [mul_assoc]
  exact (hk.norm_sub_le hvx hvy).trans (mul_le_mul_of_nonneg_left hv (by positivity))

/-- A first-order expansion for a pair of points approaching the same center. -/
theorem WedgeOrder.taylor {x y : ℂ → ℂ}
    (hf : AnalyticAt ℂ f a) (hx : WedgeOrder c (fun v => x v - a) q)
    (hy : WedgeOrder c (fun v => y v - a) q) (hq : 0 < q)
    (hxy : WedgeOrder c (fun v => x v - y v) p) :
    WedgeOrder c (fun v => f (x v) - f (y v) - deriv f a * (x v - y v)) (p+q) := by
  obtain ⟨C,hC,hs⟩ := hxy
  obtain ⟨U,hU,hx'⟩ := hx
  obtain ⟨V,hV,hy'⟩ := hy
  obtain ⟨K,S,hS,hk⟩ := hf.deriv.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem hS hf.eventually_analyticAt)
  have ht := (tip_pow c hq).const_mul (U+V)
  rw [mul_zero] at ht
  refine ⟨K * (U+V) * C,by positivity,?_⟩
  filter_upwards [hs,hx',hy',ht.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin]
    with v hv h₁ h₂ h₃ hw
  let r := (U+V)*‖v-1‖^q
  have hball : closedBall a r ⊆ S ∩ {u | AnalyticAt ℂ f u} :=
    (closedBall_subset_closedBall (le_of_lt h₃)).trans hb
  have hxv : x v ∈ closedBall a r := by
    rw [mem_closedBall,dist_eq_norm]
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV) (by positivity))
  have hyv : y v ∈ closedBall a r := by
    rw [mem_closedBall,dist_eq_norm]
    exact h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU) (by positivity))
  let g := fun z => f z - deriv f a * z
  have hd : ∀ u ∈ closedBall a r, HasDerivWithinAt g (deriv f u - deriv f a) (closedBall a r) u := by
    intro u hu
    have ha : AnalyticAt ℂ f u := (hball hu).2
    apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_one] using! ha.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' u).const_mul (deriv f a))
  have hd' : ∀ u ∈ closedBall a r, ‖deriv f u - deriv f a‖ ≤ K * r := by
    intro u hu
    apply (hk.norm_sub_le (hball hu).1 (mem_of_mem_nhds hS)).trans
    exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hu) (by positivity)
  have h := (convex_closedBall a r).norm_image_sub_le_of_norm_hasDerivWithin_le hd hd' hyv hxv
  rw [show f (x v) - f (y v) - deriv f a * (x v-y v) = g (x v) - g (y v) by unfold g; ring,
    Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr (wedge_ne hw)))]
  apply (h.trans (mul_le_mul_of_nonneg_left hv (by unfold r; positivity))).trans
  exact le_of_eq (by unfold r; ring)

theorem WedgeOrder.taylor_center {x : ℂ → ℂ}
    (hf : AnalyticAt ℂ f a) (hx : WedgeOrder c (fun v => x v - a) p) (hp : 0 < p) :
    WedgeOrder c (fun v => f (x v) - f a - deriv f a * (x v-a)) (p+p) := by
  apply WedgeOrder.taylor (y := fun _ => a) hf hx _ hp hx
  simpa only [sub_self] using (WedgeOrder.zero c p)

end MirrorPeriods.Sunset
