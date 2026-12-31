module

public import MirrorPeriods.SunsetExtra.AmbientMatchChart

/-!
# Matching lifted power coordinates at a common value
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Set Filter
open scoped Topology


variable {K K' : Set ℂ} {h B h' B' : ℂ → ℂ} {z u w β : ℂ}

theorem MatchingChart.local_lift (A : MatchingChart h z w) (hz : z ∈ interior K)
    {φ : ℂ → ℂ} (ha : AnalyticAt ℂ φ 0) (h₀ : φ 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), A.lift (φ t) ∈ K ∧ h (A.lift (φ t)) = w + (φ t)^A.m := by
  have hl := A.lift_analytic.continuousAt.tendsto
  rw [A.lift_zero] at hl
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  exact ht.eventually ((hl.eventually
    (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hz))).and A.right)

theorem MatchingChart.local_match (A : MatchingChart h z w) (D : MatchingChart h' u w)
    (hz : z ∈ interior K) (hu : u ∈ interior K') (hβ : β^D.m = 1)
    (he : ∀ᶠ t : ℂ in 𝓝 0, B (A.lift (t^D.m)) = B' (D.lift (β * t^A.m))) :
    w ∈ interior (matchSet K K' h B h' B') := by
  have hl := A.local_lift hz (analyticAt_id.fun_pow D.m) (zero_pow D.pos.ne')
  have hr := D.local_lift hu
    ((analyticAt_const (v := β)).fun_mul (analyticAt_id.fun_pow A.m))
    (by simp [zero_pow A.pos.ne'])
  rw [mem_interior_iff_mem_nhds]
  refine matching_eventually_power (Nat.mul_pos A.pos D.pos) ?_
  filter_upwards [hl, hr, he] with t ht ht' he'
  refine ⟨_, ht.1, _, ht'.1, ?_, ?_, he'⟩
  · simpa only [id_eq, Nat.mul_comm A.m D.m, pow_mul] using ht.2
  simpa only [id_eq, pow_mul, mul_pow, hβ, one_mul] using ht'.2

theorem MatchingChart.excludes_all (A : MatchingChart h z w) (D : MatchingChart h' u w)
    (hz : z ∈ interior K) (hu : u ∈ interior K') (hb : AnalyticAt ℂ B z)
    (hb' : AnalyticAt ℂ B' u) (hw : w ∉ interior (matchSet K K' h B h' B')) :
    ∀ᶠ t : ℂ in 𝓝 0, t ≠ 0 →
      ∀ β : ℂ, β^D.m = 1 → B (A.lift (t^D.m)) ≠ B' (D.lift (β * t^A.m)) := by
  have hl : AnalyticAt ℂ (fun t : ℂ => B (A.lift (t^D.m))) 0 :=
    (hb.comp_of_eq A.lift_analytic A.lift_zero).comp_of_eq
      (analyticAt_id.fun_pow D.m) (zero_pow D.pos.ne')
  apply (eventually_nhdsWithin_iff (s := ({0}ᶜ : Set ℂ))).mp
  simp_rw [← Polynomial.mem_nthRootsFinset D.pos]
  rw [Finset.eventually_all]
  intro β hβ
  have hr : AnalyticAt ℂ (fun t : ℂ => B' (D.lift (β*t^A.m))) 0 :=
    (hb'.comp_of_eq D.lift_analytic D.lift_zero).comp_of_eq
      ((analyticAt_const (v := β)).fun_mul (analyticAt_id.fun_pow A.m))
      (by simp [zero_pow A.pos.ne'])
  refine (hl.eventually_eq_or_eventually_ne hr).resolve_left ?_
  exact fun he => hw (A.local_match D hz hu
    ((Polynomial.mem_nthRootsFinset D.pos 1).mp hβ) he)

theorem MatchingChart.excludes_near (A : MatchingChart h z w) (D : MatchingChart h' u w)
    (hz : z ∈ interior K) (hu : u ∈ interior K') (hb : AnalyticAt ℂ B z)
    (hb' : AnalyticAt ℂ B' u) (hw : w ∉ interior (matchSet K K' h B h' B')) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,u), h p.1 = h' p.2 → h p.1 ≠ w → B p.1 ≠ B' p.2 := by
  have ht := matching_root_near D.pos (A.excludes_all D hz hu hb hb' hw)
  have hc := A.coord_analytic.continuousAt.tendsto
  rw [A.coord_zero] at hc
  have hl := (hc.eventually ht).and (A.left.and A.evaluate)
  have hr := D.left.and D.evaluate
  filter_upwards [(continuousAt_fst (p := (z,u))).tendsto.eventually hl,
    (continuousAt_snd (p := (z,u))).tendsto.eventually hr] with p hp hp' he hn
  obtain ⟨⟨t,ht₁,ht₂⟩,h₁,h₂⟩ := hp
  obtain ⟨h₃,h₄⟩ := hp'
  have hne : t ≠ 0 := by
    rintro rfl
    rw [h₂, ← ht₁, zero_pow D.pos.ne', zero_pow A.pos.ne', add_zero] at hn
    exact hn rfl
  let β := D.coord p.2 / t^A.m
  have hβ : β^D.m = 1 := by
    unfold β
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hne)), ← pow_mul,
      Nat.mul_comm, pow_mul, ht₁]
    exact add_left_cancel (h₄.symm.trans (he.symm.trans h₂))
  have hb₀ : β*t^A.m = D.coord p.2 := div_mul_cancel₀ _ (pow_ne_zero _ hne)
  have hno := ht₂ hne β hβ
  simpa only [ht₁, hb₀, h₁, h₃] using hno

end MirrorPeriods.Sunset