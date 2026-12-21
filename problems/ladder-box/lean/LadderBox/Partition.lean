import LadderBox.LogSectors
import LadderBox.GapChange

/-!
# Sorting the two sign counts

The finite partition ignores only the null coordinate hyperplanes.
Exchanging the ordered arrays preserves volume and the integrand. Consequently
only the upper triangle of the count square is needed for integrability and
the integral, with multiplicity one on the diagonal and two elsewhere.
-/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory OrderedGaps Finset
variable {n k p : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The sector in the variables of the logarithmic integral. The Boolean
coordinate selects the first array at false and the second at true. -/
def orderedSignRegion (n k p : ℕ) : Set (P n) :=
  {w | (fun a : Gap (n+1) => if a.1 then w.2.1 a.2 else w.1 a.2) ∈
    logSector (fun b => if b then p else k) (n+1) ∧
      (∀ i, 0 < w.2.2.1 i) ∧ 0 < w.2.2.2}

theorem orderedSignRegion_eq (c : Counts n) :
    orderedSignRegion n c.1.val c.2.val = logPiece c := by
  ext w
  constructor
  · intro h
    exact ⟨⟨(h.1 false).1, (h.1 true).1, h.2⟩, (h.1 false).2, (h.1 true).2⟩
  · intro h
    refine ⟨?_, h.1.2.2⟩
    intro b
    cases b
    · exact ⟨h.1.1, h.2.1⟩
    · exact ⟨h.1.2.1, h.2.2⟩

theorem orderedSignRegion_eq_piece (hk : k ≤ n+1) (hp : p ≤ n+1) :
    orderedSignRegion n k p =
      logPiece (n := n) (⟨k, Nat.lt_succ_of_le hk⟩, ⟨p, Nat.lt_succ_of_le hp⟩) :=
  orderedSignRegion_eq (n := n) (⟨k, by omega⟩, ⟨p, by omega⟩)

theorem orderedSignRegion_open (hk : k ≤ n+1) (hp : p ≤ n+1) :
    IsOpen (orderedSignRegion n k p) := by
  rw [orderedSignRegion_eq_piece hk hp]
  exact logPiece_open _

theorem orderedSignRegion_disjoint {i j : ℕ} (hk : k ≤ n+1) (hp : p ≤ n+1)
    (hi : i ≤ n+1) (hj : j ≤ n+1) (hne : (k,p) ≠ (i,j)) :
    Disjoint (orderedSignRegion n k p) (orderedSignRegion n i j) := by
  rw [orderedSignRegion_eq_piece hk hp, orderedSignRegion_eq_piece hi hj]
  exact logPiece_disjoint n fun he => hne (congrArg
    (fun c : Counts n => (c.1.val,c.2.val)) he)

theorem logRegion_orderedSignRegions (n : ℕ) :
    logRegion n =ᵐ[volume] ⋃ k ∈ range (n+2), ⋃ p ∈ range (n+2), orderedSignRegion n k p := by
  refine (logRegion_pieces n).trans (Filter.Eventually.of_forall ?_)
  intro w
  apply propext
  change w ∈ (⋃ c : Counts n, logPiece c) ↔ w ∈
    (⋃ k ∈ range (n+2), ⋃ p ∈ range (n+2), orderedSignRegion n k p)
  simp only [Set.mem_iUnion, mem_range]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c.1.val, c.1.isLt, c.2.val, c.2.isLt, by rwa [orderedSignRegion_eq]⟩
  · rintro ⟨k,hk,p,hp,hw⟩
    refine ⟨(⟨k,hk⟩, ⟨p,hp⟩), ?_⟩
    rwa [← orderedSignRegion_eq]

theorem logRegion_integrable_iff_ordered {f : P n → E} :
    IntegrableOn f (logRegion n) ↔
      ∀ k p : ℕ, k ≤ n+1 → p ≤ n+1 → IntegrableOn f (orderedSignRegion n k p) := by
  rw [integrableOn_congr_set_ae (logRegion_pieces n), integrableOn_finite_iUnion]
  constructor
  · intro h k p hk hp
    rw [orderedSignRegion_eq_piece hk hp]
    exact h _
  · intro h c
    rw [← orderedSignRegion_eq]
    exact h c.1.val c.2.val (Nat.le_of_lt_succ c.1.isLt) (Nat.le_of_lt_succ c.2.isLt)

variable [NormedSpace ℝ E]

/-- The Bochner integral as a sum over both natural-number sign counts. -/
theorem logRegion_integral_ordered {f : P n → E}
    (hi : ∀ k p : ℕ, k ≤ n+1 → p ≤ n+1 → IntegrableOn f (orderedSignRegion n k p)) :
    (∫ w in logRegion n, f w) =
      ∑ k ∈ range (n+2), ∑ p ∈ range (n+2), ∫ w in orderedSignRegion n k p, f w := by
  have hm : ∀ c : Counts n, IntegrableOn f (logPiece c) := by
    intro c
    rw [← orderedSignRegion_eq]
    exact hi _ _ (Nat.le_of_lt_succ c.1.isLt) (Nat.le_of_lt_succ c.2.isLt)
  rw [setIntegral_congr_set (logRegion_pieces n),
    integral_iUnion_fintype (fun c => (logPiece_open c).measurableSet)
      (logPiece_disjoint n) hm, Fintype.sum_prod_type]
  simp only [← orderedSignRegion_eq, ← Fin.sum_univ_eq_sum_range]

/-- The volume-preserving permutation of the two ordered lists, leaving
all exponential variables fixed. -/
def swapLogs (n : ℕ) : P n ≃ᵐ P n :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (V n × ℝ))).trans
      MeasurableEquiv.prodAssoc)

theorem swapLogs_apply (w : P n) : swapLogs n w = (w.2.1, w.1, w.2.2) := rfl

theorem swapLogs_volume (n : ℕ) : MeasurePreserving (swapLogs n) := by
  have ha : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (V n × V n) × (V n × ℝ) ≃ᵐ P n) :=
    volume_preserving_prodAssoc
  have hs : MeasurePreserving (Prod.swap : V n × V n → V n × V n) :=
    Measure.measurePreserving_swap
  exact ha.comp ((hs.prod (MeasurePreserving.id (volume : Measure (V n × ℝ)))).comp
    (MeasurePreserving.symm _ ha))

theorem swapLogs_preimage (n k p : ℕ) :
    swapLogs n ⁻¹' orderedSignRegion n k p = orderedSignRegion n p k := by
  ext w
  constructor
  · intro hw
    refine ⟨?_, hw.2⟩
    intro b
    cases b
    · exact hw.1 true
    · exact hw.1 false
  · intro hw
    refine ⟨?_, hw.2⟩
    intro b
    cases b
    · exact hw.1 true
    · exact hw.1 false

theorem logCore_swapLogs (x q : ℝ) (w : P n) :
    logCore x q (swapLogs n w) = logCore x q w := by
  simp only [logCore, logH, H, fromLogs, swapLogs_apply]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [add_comm (w.2.1 i)]
  have he (j : Fin (n+1)) :
      expList q w.2.1 j + expList q w.1 j + expList q w.2.1 j * expList q w.1 j =
        expList q w.1 j + expList q w.2.1 j + expList q w.1 j * expList q w.2.1 j := by ring
  simp only [he]

omit [NormedSpace ℝ E] in
theorem orderedSignRegion_integrable_swap {f : P n → E}
    (hs : ∀ w, f (swapLogs n w) = f w) (k p : ℕ) :
    IntegrableOn f (orderedSignRegion n k p) ↔ IntegrableOn f (orderedSignRegion n p k) := by
  have he : f ∘ swapLogs n = f := funext hs
  rw [← (swapLogs_volume n).integrableOn_comp_preimage (swapLogs n).measurableEmbedding,
    swapLogs_preimage, he]

theorem orderedSignRegion_integral_swap {f : P n → E}
    (hs : ∀ w, f (swapLogs n w) = f w) (k p : ℕ) :
    (∫ w in orderedSignRegion n k p, f w) = ∫ w in orderedSignRegion n p k, f w := by
  rw [← (swapLogs_volume n).setIntegral_preimage_emb (swapLogs n).measurableEmbedding,
    swapLogs_preimage]
  simp only [hs]


theorem logPiece_integrable_swap (x q : ℝ) (c : Counts n) :
    IntegrableOn (logCore x q) (logPiece c) ↔ IntegrableOn (logCore x q) (logPiece c.swap) := by
  rw [← orderedSignRegion_eq, ← orderedSignRegion_eq]
  exact orderedSignRegion_integrable_swap (logCore_swapLogs x q) c.1.val c.2.val

theorem logPiece_integral_swap (x q : ℝ) (c : Counts n) :
    (∫ w in logPiece c, logCore x q w) = ∫ w in logPiece c.swap, logCore x q w := by
  rw [← orderedSignRegion_eq, ← orderedSignRegion_eq]
  exact orderedSignRegion_integral_swap (logCore_swapLogs x q) c.1.val c.2.val

omit [NormedSpace ℝ E] in
theorem logRegion_integrable_iff_sorted {f : P n → E}
    (hs : ∀ w, f (swapLogs n w) = f w) :
    IntegrableOn f (logRegion n) ↔
      ∀ k p : ℕ, k ≤ p → p ≤ n+1 → IntegrableOn f (orderedSignRegion n k p) := by
  rw [logRegion_integrable_iff_ordered]
  refine ⟨fun h k p hkp hp => h k p (hkp.trans hp) hp, ?_⟩
  intro h k p hk hp
  rcases le_total k p with hkp | hpk
  · exact h k p hkp hp
  · exact (orderedSignRegion_integrable_swap hs k p).mpr (h p k hpk hk)

/-- The lower triangle has the same sum as its strict upper counterpart. -/
theorem sum_sorted (N : ℕ) (f : ℕ → ℕ → ℝ) (hs : ∀ k p, f k p = f p k) :
    (∑ k ∈ range N, ∑ p ∈ range N, f k p) =
      ∑ k ∈ range N, ∑ p ∈ Ico k N, (if k = p then 1 else 2) * f k p := by
  let A (k p : ℕ) := if k ≤ p then f k p else 0
  let B (k p : ℕ) := if k < p then f k p else 0
  calc
    _ = ∑ k ∈ range N, ∑ p ∈ range N, (A k p + B p k) := by
      refine sum_congr rfl (fun k _ => sum_congr rfl fun p _ => ?_)
      rcases le_or_gt k p with he | he
      · simp [A, B, he, he.not_gt]
      · simp [A, B, he, he.not_ge, hs p k]
    _ = ∑ k ∈ range N, ∑ p ∈ range N, (A k p + B k p) := by
      simp only [sum_add_distrib]
      exact congrArg (_ + ·) (sum_comm (s := range N) (t := range N))
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      have he : Ico k N = (range N).filter (fun p => k ≤ p) := by
        ext p
        simp [and_comm]
      rw [he, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy k p with hl | rfl | hg
      · simp [A, B, hl, hl.le, hl.ne, two_mul]
      · simp [A, B]
      · simp [A, B, hg.not_ge, hg.not_gt]

theorem logRegion_integral_sorted (x q : ℝ)
    (hi : ∀ k p : ℕ, k ≤ p → p ≤ n+1 → IntegrableOn (logCore x q) (orderedSignRegion n k p)) :
    (∫ w in logRegion n, logCore x q w) =
      ∑ k ∈ range (n+2), ∑ p ∈ Ico k (n+2),
        (if k = p then 1 else 2) * ∫ w in orderedSignRegion n k p, logCore x q w := by
  have hs := logCore_swapLogs (n := n) x q
  have h := (logRegion_integrable_iff_sorted hs).mpr hi
  rw [logRegion_integral_ordered (logRegion_integrable_iff_ordered.mp h)]
  exact sum_sorted _ _ (orderedSignRegion_integral_swap hs)

/-- Integrability of the positive-orthant integral reduces to sorted sectors. -/
theorem schwinger_integrable_iff_sorted {x q : ℝ} (n : ℕ) (hx : 0 < x) (hq : 0 < q) :
    IntegrableOn (schwinger x q) (positive n) ↔
      ∀ k p : ℕ, k ≤ p → p ≤ n+1 → IntegrableOn (logCore x q) (orderedSignRegion n k p) :=
  (logCore_integrable_iff n hx hq).trans (logRegion_integrable_iff_sorted (logCore_swapLogs x q))

/-- The box before averaging over sign counts, with ties counted once. -/
theorem box_sorted {x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hi : ∀ k p : ℕ, k ≤ p → p ≤ n+1 → IntegrableOn (logCore x q) (orderedSignRegion n k p)) :
    q ^ (2 * (n+1)) * box n x q =
      Real.exp (-((n:ℝ)+1) * Real.eulerMascheroniConstant * q) *
        x ^ (-((n:ℝ)+1) * q) *
        ∑ k ∈ range (n+2), ∑ p ∈ Ico k (n+2),
          (if k = p then 1 else 2) * ∫ w in orderedSignRegion n k p, logCore x q w := by
  rw [box_log n hx hq, logRegion_integral_sorted x q hi]

end LadderBox.Ordered
