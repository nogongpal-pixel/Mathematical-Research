module

public import MirrorPeriods.SunsetExtra.AmbientMatchLift

/-!
# Propagation of analytic matching across ramified fibers
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Set Filter
open scoped Topology


variable {K K' V : Set ℂ} {h B h' B' : ℂ → ℂ} {w : ℂ}

theorem MatchingData.cluster (d : MatchingData K h B V) (e : MatchingData K' h' B' V)
    (hf : ∃ᶠ v in 𝓝 w, v ∈ matchSet K K' h B h' B' ∧ v ≠ w) :
    ∃ z ∈ K, ∃ u ∈ K', h z = w ∧ h' u = w ∧
      ∃ᶠ p : ℂ × ℂ in 𝓝 (z,u), h p.1 = h' p.2 ∧ h p.1 ≠ w ∧ B p.1 = B' p.2 := by
  let r := ‖w‖ + 1
  let T := {x | x ∈ K ∧ ‖h x‖ ≤ r} ×ˢ {y | y ∈ K' ∧ ‖h' y‖ ≤ r}
  let S := {p : ℂ × ℂ | p ∈ T ∧ h p.1 = h' p.2 ∧ h p.1 ≠ w ∧ B p.1 = B' p.2}
  have hc : IsCompact T := (d.compact r).prod (e.compact r)
  have hst : closure S ⊆ T := closure_minimal (fun _ hp => hp.1) hc.isClosed
  have hs := hc.of_isClosed_subset isClosed_closure hst
  have hcont : ContinuousOn (Prod.map h h') (closure S) :=
    (d.continuous.prodMap e.continuous).mono fun _ hp => ⟨(hst hp).1.1,(hst hp).2.1⟩
  have him := (hs.image_of_continuousOn hcont).isClosed
  have hbound : ∀ᶠ v in 𝓝 w, ‖v‖ < r :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖w‖))
  have hseen : (w,w) ∈ (Prod.map h h') '' closure S := by
    refine him.mem_of_frequently_of_tendsto ?_ (tendsto_id.prodMk_nhds tendsto_id)
    refine (hf.and_eventually hbound).mono ?_
    rintro v ⟨⟨⟨x,hx,y,hy,he,he',hxy⟩,hne⟩,hv⟩
    have ht : (x,y) ∈ T := ⟨⟨hx, by simpa [he] using hv.le⟩,
      ⟨hy, by simpa [he'] using hv.le⟩⟩
    exact ⟨(x,y), subset_closure ⟨ht, he.trans he'.symm,
      he.trans_ne hne, hxy⟩, Prod.ext he he'⟩
  obtain ⟨⟨z,u⟩,hp,he⟩ := hseen
  refine ⟨z, (hst hp).1.1, u, (hst hp).2.1,
    congrArg Prod.fst he, congrArg Prod.snd he, ?_⟩
  exact (mem_closure_iff_frequently.mp hp).mono fun _ hq => hq.2

theorem MatchingData.close (d : MatchingData K h B V) (e : MatchingData K' h' B' V)
    (hw : w ∈ V) (hc : w ∈ closure (interior (matchSet K K' h B h' B'))) :
    w ∈ interior (matchSet K K' h B h' B') := by
  by_contra hn
  have hf := (mem_closure_iff_frequently.mp hc).mono
    (fun _ hi => And.intro (interior_subset hi) (ne_of_mem_of_not_mem hi hn))
  obtain ⟨z,hz,u,hu,he,he',hp⟩ := d.cluster e hf
  obtain ⟨hz',ha,hb,hnc⟩ := d.regular z hz (he.symm ▸ hw)
  obtain ⟨hu',ha',hb',hnc'⟩ := e.regular u hu (he'.symm ▸ hw)
  obtain ⟨A⟩ := matching_chart ha he hnc
  obtain ⟨D⟩ := matching_chart ha' he' hnc'
  obtain ⟨p,⟨h₁,h₂,h₃⟩,hex⟩ :=
    (hp.and_eventually (A.excludes_near D hz' hu' hb hb' hn)).exists
  exact hex h₁ h₂ h₃

/-- An open set of matching pairs above a preconnected target propagates
through every fiber, including simultaneous ramification points. -/
theorem MatchingData.propagate (d : MatchingData K h B V) (e : MatchingData K' h' B' V)
    (hv : IsPreconnected V)
    (he : (V ∩ interior (matchSet K K' h B h' B')).Nonempty) :
    V ⊆ interior (matchSet K K' h B h' B') := by
  let S := interior (matchSet K K' h B h' B')
  have hsub : V ⊆ S ∪ (closure S)ᶜ := by
    intro w hw
    exact or_iff_not_imp_right.mpr fun hn => d.close e hw (not_not.mp hn)
  have hd : Disjoint S (closure S)ᶜ := disjoint_compl_right.mono_left subset_closure
  exact hv.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hd hsub he

end MirrorPeriods.Sunset