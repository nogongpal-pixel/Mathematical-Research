module

public import MirrorPeriods.SunsetExtra.AmbientMatchData

/-!
# Local power coordinates for nonconstant analytic maps
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Set Filter
open scoped Topology


variable {f : ℂ → ℂ} {z w : ℂ} {m : ℕ}

theorem matching_inverse (ha : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f z) ∧ g (f z) = z ∧
      (∀ᶠ x in 𝓝 z, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f z), f (g y) = y) := by
  let g := ha.hasStrictDerivAt.localInverse f _ _ hd
  have hl : ∀ᶠ x in 𝓝 z, g (f x) = x := ha.hasStrictDerivAt.eventually_left_inverse hd
  refine ⟨g, ?_, hl.self_of_nhds, hl, ha.hasStrictDerivAt.eventually_right_inverse hd⟩
  apply (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp
  exact analyticAt_id.congr (hl.mono fun _ hx => hx.symm)

theorem matching_root (ha : AnalyticAt ℂ f z) (hf : f z ≠ 0) (hm : 0 < m) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ ∀ᶠ x in 𝓝 z, q x ^ m = f x := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (f z) hm
  have hne : c ≠ 0 := by
    rintro rfl
    exact hf (hc.symm.trans (zero_pow hm.ne'))
  have hd : deriv (fun x : ℂ => x^m) c ≠ 0 := by
    rw [(hasDerivAt_pow m c).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hne)
  obtain ⟨g,hg,hc',_,hr⟩ := matching_inverse (analyticAt_id.fun_pow m) hd
  change AnalyticAt ℂ g (c^m) at hg
  change g (c^m) = c at hc'
  change ∀ᶠ y in 𝓝 (c^m), (g y)^m = y at hr
  rw [hc] at hg hc' hr
  exact ⟨g ∘ f, hg.comp ha, hc'.trans_ne hne, ha.continuousAt.tendsto.eventually hr⟩

theorem matching_power (ha : AnalyticAt ℂ f z) (he : f z = w)
    (hn : ¬ (f =ᶠ[𝓝 z] fun _ => f z)) :
    ∃ m : ℕ, 0 < m ∧ ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ z ∧ φ z = 0 ∧
      deriv φ z ≠ 0 ∧ ∀ᶠ x in 𝓝 z, f x = w + (φ x)^m := by
  have hnc : ¬ ∀ᶠ x in 𝓝 z, f x - w = 0 := by
    intro h
    exact hn (h.mono fun _ hx => (sub_eq_zero.mp hx).trans he.symm)
  obtain ⟨m,g,hg,hg₀,hpow⟩ :=
    (ha.fun_sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnc
  have hm : 0 < m := by
    by_contra! h
    have hz := hpow.self_of_nhds
    simp [he, Nat.eq_zero_of_le_zero h, hg₀.symm] at hz
  obtain ⟨q,hq,hq₀,hr⟩ := matching_root hg hg₀ hm
  let φ (x : ℂ) := (x-z) * q x
  refine ⟨m, hm, φ, (analyticAt_id.fun_sub analyticAt_const).fun_mul hq, by simp [φ], ?_, ?_⟩
  · have hd : HasDerivAt φ (q z) z := by
      simpa using! (((hasDerivAt_id' z).sub_const z).mul hq.differentiableAt.hasDerivAt)
    exact hd.deriv.trans_ne hq₀
  filter_upwards [hpow, hr] with x hx hx'
  unfold φ
  rw [mul_pow, hx', ← smul_eq_mul, ← hx]
  ring

/-- An analytic power coordinate and its inverse near a point of a fiber. -/
structure MatchingChart (f : ℂ → ℂ) (z w : ℂ) where
  m : ℕ
  pos : 0 < m
  coord : ℂ → ℂ
  lift : ℂ → ℂ
  coord_zero : coord z = 0
  lift_zero : lift 0 = z
  coord_analytic : AnalyticAt ℂ coord z
  lift_analytic : AnalyticAt ℂ lift 0
  left : ∀ᶠ x in 𝓝 z, lift (coord x) = x
  evaluate : ∀ᶠ x in 𝓝 z, f x = w + (coord x)^m
  right : ∀ᶠ t in 𝓝 0, f (lift t) = w + t^m

theorem matching_chart (ha : AnalyticAt ℂ f z) (he : f z = w)
    (hn : ¬ (f =ᶠ[𝓝 z] fun _ => f z)) :
    Nonempty (MatchingChart f z w) := by
  obtain ⟨m,hm,φ,hφ,h₀,hd,he'⟩ := matching_power ha he hn
  obtain ⟨ψ,hψ,h₁,hl,hr⟩ := matching_inverse hφ hd
  rw [h₀] at hψ h₁ hr
  refine ⟨⟨m,hm,φ,ψ,h₀,h₁,hφ,hψ,hl,he',?_⟩⟩
  have ht := hψ.continuousAt.tendsto
  rw [h₁] at ht
  filter_upwards [ht.eventually he', hr] with t ht' ht''
  rw [ht', ht'']

theorem matching_eventually_power {P : ℂ → Prop} (hm : 0 < m)
    (he : ∀ᶠ t : ℂ in 𝓝 0, P (w + t^m)) : ∀ᶠ v in 𝓝 w, P v := by
  let f (t : ℂ) := w + t^m
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.add (analyticAt_id.pow _)
  have h₀ : f 0 = w := by simp [f, zero_pow hm.ne']
  have hn : ¬ ∀ᶠ t in 𝓝 0, f t = f 0 := by
    intro h
    obtain ⟨t,ht,ht'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
    rw [h₀] at ht
    exact pow_ne_zero m ht' (add_left_cancel (ht.trans (add_zero w).symm))
  have hmap := hf.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  rw [h₀] at hmap
  exact (eventually_map.mpr he).filter_mono hmap

theorem matching_root_near {P : ℂ → Prop} (hm : 0 < m)
    (he : ∀ᶠ t in 𝓝 0, P t) :
    ∀ᶠ x : ℂ in 𝓝 0, ∃ t : ℂ, t^m = x ∧ P t := by
  refine matching_eventually_power hm ?_
  filter_upwards [he] with t ht
  exact ⟨t, (zero_add _).symm, ht⟩

end MirrorPeriods.Sunset