import LadderBox.LogIntegral

/-! Partition the ordered domain by the two sign counts. -/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory Matrix Finset Filter Topology
open scoped ENNReal
variable {n : ℕ} {x q : ℝ}

local instance : Measure.IsAddHaarMeasure (volume : Measure (P n)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n)) :=
    isAddHaarMeasure_volume_pi (Fin (n+1))
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure ℝ)
  letI : Measure.IsAddHaarMeasure (volume : Measure (V n × V n × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure (V n × ℝ))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (V n)) (volume : Measure (V n × V n × ℝ))

/-- Convergence equivalence with the constant normalization removed. -/
theorem logCore_integrable_iff (n : ℕ) (hx : 0 < x) (hq : 0 < q) :
    IntegrableOn (schwinger x q) (positive n) ↔ IntegrableOn (logCore x q) (logRegion n) := by
  rw [(schwinger_logs n hx hq).integrable]
  have hc : x⁻¹ * (q ^ (2 * (n+1)))⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero hx.ne') (inv_ne_zero (pow_ne_zero _ hq.ne'))
  exact integrable_smul_iff hc (logCore x q)

abbrev Counts (n : ℕ) := Fin (n+2) × Fin (n+2)

def signs (k : Fin (n+2)) (v : V n) : Prop :=
  (∀ i : Fin (n+1), i.val < k.val → v i < 0) ∧
  (∀ i : Fin (n+1), k.val ≤ i.val → 0 < v i)

def logPiece (c : Counts n) : Set (P n) :=
  {p | p ∈ logRegion n ∧ signs c.1 p.1 ∧ signs c.2 p.2.1}

theorem signs_unique {v : V n} {i j : Fin (n+2)} (hi : signs i v) (hj : signs j v) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((hi.2 ⟨i.val,by omega⟩ le_rfl).not_ge
      (hj.1 ⟨i.val,by omega⟩ h).le)
  · exact h
  · exact False.elim ((hj.2 ⟨j.val,by omega⟩ le_rfl).not_ge
      (hi.1 ⟨j.val,by omega⟩ h).le)

theorem signs_exists {v : V n} (hm : StrictMono v) (hn : ∀ i, v i ≠ 0) :
    ∃ k, signs k v := by
  let s := univ.filter (fun i => 0 < v i)
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    have hi : 0 < v i := (mem_filter.mp (min'_mem s hs)).2
    refine ⟨i.castSucc, ?_, ?_⟩
    · intro j hj
      exact lt_of_le_of_ne (le_of_not_gt (fun h =>
        (show j < i from hj).not_ge (min'_le s j (mem_filter.mpr ⟨mem_univ _,h⟩)))) (hn j)
    · intro j hj
      exact lt_of_lt_of_le hi (hm.monotone (show i ≤ j from hj))
  · refine ⟨Fin.last (n+1), ?_, ?_⟩
    · intro j _
      exact lt_of_le_of_ne (le_of_not_gt (fun h =>
        hs ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) (hn j)
    · intro j hj
      exact False.elim (j.isLt.not_ge hj)

theorem logPiece_disjoint (n : ℕ) :
    Pairwise fun i j : Counts n => Disjoint (logPiece i) (logPiece j) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj =>
    hij (Prod.ext (signs_unique hi.2.1 hj.2.1) (signs_unique hi.2.2 hj.2.2))

theorem logPiece_open (c : Counts n) : IsOpen (logPiece c) := by
  have hsign {f : P n → V n} (hf : Continuous f) {p : P n} {k : Fin (n+2)}
      (h : signs k (f p)) : ∀ᶠ q in 𝓝 p, signs k (f q) := by
    apply Filter.Eventually.and
    · apply eventually_all.mpr
      intro j
      by_cases hj : j.val < k.val
      · have hc : ContinuousAt (fun v => f v j) p := by fun_prop
        exact (hc.eventually_lt continuousAt_const (h.1 j hj)).mono fun _ hv _ => hv
      · exact Eventually.of_forall fun _ e => False.elim (hj e)
    · apply eventually_all.mpr
      intro j
      by_cases hj : k.val ≤ j.val
      · have hc : ContinuousAt (fun v => f v j) p := by fun_prop
        exact (continuousAt_const.eventually_lt hc (h.2 j hj)).mono fun _ hv _ => hv
      · exact Eventually.of_forall fun _ e => False.elim (hj e)
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hl : ∀ᶠ q in 𝓝 p, q ∈ logRegion n := (logRegion_open n).mem_nhds hp.1
  exact hl.and ((hsign continuous_fst hp.2.1).and (hsign continuous_snd.fst hp.2.2))

private theorem nz_ae (L : P n →ₗ[ℝ] ℝ) (y : P n) (hy : L y ≠ 0) :
    ∀ᵐ p : P n, L p ≠ 0 := by
  have hn : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hm : y ∈ LinearMap.ker L := by rw [h]; exact Submodule.mem_top
    exact hy hm
  rw [ae_iff]
  simpa only [not_not] using Measure.addHaar_submodule volume (LinearMap.ker L) hn

theorem logRegion_pieces (n : ℕ) :
    logRegion n =ᵐ[volume] ⋃ c : Counts n, logPiece c := by
  have ha : ∀ᵐ p : P n, ∀ i, p.1 i ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    let L : P n →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)
    exact nz_ae L (1,0,0,0) one_ne_zero
  have hb : ∀ᵐ p : P n, ∀ i, p.2.1 i ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    let L : P n →ₗ[ℝ] ℝ := (LinearMap.proj i).comp
      ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
    exact nz_ae L (0,1,0,0) one_ne_zero
  filter_upwards [ha,hb] with p h1 h2
  apply propext
  change p ∈ logRegion n ↔ p ∈ ⋃ c : Counts n, logPiece c
  rw [Set.mem_iUnion]
  constructor
  · intro hp
    obtain ⟨k,hk⟩ := signs_exists hp.1 h1
    obtain ⟨l,hl⟩ := signs_exists hp.2.1 h2
    exact ⟨(k,l),hp,hk,hl⟩
  · rintro ⟨c,hc⟩
    exact hc.1

theorem logSector_integrable_iff (n : ℕ) (hx : 0 < x) (hq : 0 < q) :
    IntegrableOn (schwinger x q) (positive n) ↔
      ∀ c : Counts n, IntegrableOn (logCore x q) (logPiece c) := by
  rw [logCore_integrable_iff n hx hq, integrableOn_congr_set_ae (logRegion_pieces n),
    integrableOn_finite_iUnion]

theorem logRegion_integral {f : P n → ℝ}
    (h : ∀ c : Counts n, IntegrableOn f (logPiece c)) :
    ∫ p in logRegion n, f p = ∑ c : Counts n, ∫ p in logPiece c, f p := by
  rw [setIntegral_congr_set (logRegion_pieces n)]
  exact integral_iUnion_fintype (fun c => (logPiece_open c).measurableSet)
    (logPiece_disjoint n) h

end LadderBox.Ordered
