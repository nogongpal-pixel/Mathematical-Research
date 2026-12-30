import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Closed vertical strips bounded by functions continuous only on a segment.
Vertical sections include both endpoints and may degenerate to a singleton. -/
noncomputable section
open MeasureTheory Set Filter
namespace K3.Between

def strip (l r : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (l p.1) (r p.1)}

variable {l r : ℝ → ℝ} {a b : ℝ}

theorem compact (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b)) :
    IsCompact (strip l r a b) := by
  rcases le_or_gt a b with hab|hab
  · let c (p : ℝ × ℝ) := min b (max a p.1)
    have hc : Continuous c := continuous_const.min (continuous_const.max continuous_fst)
    have hc' (p : ℝ × ℝ) : c p ∈ Icc a b :=
      ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩
    have he : strip l r a b =
        (Prod.fst ⁻¹' Icc a b) ∩
          ({p | l (c p) ≤ p.2} ∩ {p | p.2 ≤ r (c p)}) := by
      ext p
      simp only [strip,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_Icc]
      refine and_congr_right fun h => ?_
      rw [show c p = p.1 from (congrArg (min b) (max_eq_right h.1)).trans (min_eq_right h.2)]
    have hcl : IsClosed (strip l r a b) := by
      rw [he]
      exact (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le (hl.comp_continuous hc hc') continuous_snd).inter
          (isClosed_le continuous_snd (hr.comp_continuous hc hc')))
    obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hl
    obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hr
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl
      (s := Icc a b ×ˢ Icc (l x) (r y))
    exact fun _ h => ⟨h.1,(hx h.1).trans h.2.1,h.2.2.trans (hy h.1)⟩
  · rw [show strip l r a b = ∅ by simp [strip,Icc_eq_empty_of_lt hab]]
    exact isCompact_empty

theorem area (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hab : a ≤ b) (hle : ∀ x ∈ Icc a b, l x ≤ r x) :
    volume.real (strip l r a b) = ∫ x in a..b, r x - l x := by
  have hf : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc a b)] (fun x => r x - l x) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall
      (fun x hx => sub_nonneg.mpr (hle x hx)))
  have hs : (fun x : ℝ => volume (Prod.mk x ⁻¹' strip l r a b)) =
      (Icc a b).indicator (fun x => ENNReal.ofReal (r x - l x)) := by
    funext x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' strip l r a b = Icc (l x) (r x) by
        ext y; simp only [mem_preimage,strip,mem_ofPred_eq]; simp only [hx,true_and], Real.volume_Icc]
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' strip l r a b = ∅ by
        ext y; simp only [mem_preimage,strip,mem_ofPred_eq]; simp only [hx,false_and,mem_empty_iff_false], measure_empty]
  rw [Measure.real,Measure.volume_eq_prod,Measure.prod_apply (compact hl hr).measurableSet,
    hs,lintegral_indicator measurableSet_Icc,intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc,integral_eq_lintegral_of_nonneg_ae hf
      ((hr.sub hl).aestronglyMeasurable measurableSet_Icc)]

end K3.Between
