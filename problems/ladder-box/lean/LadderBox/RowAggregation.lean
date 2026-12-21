import LadderBox.PairClassification
import LadderBox.RowValue
import LadderBox.BoundaryIntegral

/-!
# Integrating the per-site decomposition

The sum over nonempty subsets of the gap labels gives each singleton
once, and each valid row once, including the cases where the same
labels contribute at more than one site.
-/

noncomputable section
namespace LadderBox.OrderedGaps
open MeasureTheory Finset
variable {n k p : ℕ} {x : ℝ} {a b : Gap n}

private theorem labeled_mul {i : Fin n} {r : PairRow} (hab : a ≠ b)
    (he : rowLabels r i = {a,b}) (f : Gap n → ℝ) :
    f a * f b = f (rowLeft r i) * f (rowRight r i) := by
  rcases pair_orientation hab he.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact mul_comm _ _

private def tagged (k p : ℕ) (x : ℝ) (a b : Gap n)
    (i : Fin n) (r : PairRow) (w : Domain n) : ℝ :=
  if rowSite r k p i ∧ rowLabels r i = {a,b} then rowKernel r x i w else 0

private theorem tagged_sum (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hab : a ≠ b)
    (w : Domain n) (hw : ∀ j, 0 < w.1 j) :
    pairLog k p x a b w = ∑ i, ∑ r, tagged k p x a b i r w := by
  simp only [pairLog, sumLog, ← sum_sub_distrib, mixed_site_rows hkp hpn hx hw w.2 _ hab,
    mul_sum, tagged, mul_ite, mul_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
  split_ifs with he
  · rw [rowKernel, labeled_mul hab he.2]
  · rfl

private def contributionAt (k p : ℕ) (x : ℝ) (S : Finset (Gap n))
    (i : Fin n) (r : PairRow) : ℝ :=
  if rowSite r k p i ∧ rowLabels r i = S then
    gapRate n k p (rowLeft r i) * gapRate n k p (rowRight r i) * rowValue r x i else 0

private theorem pair_rows (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (hi : ∀ (i : Fin n) (r : PairRow), rowSite r k p i →
      Integrable (rowKernel r x i) (ladderMeasure (Option (Fin n)) (Gap n)))
    (hab : a ≠ b) :
    pairContribution n k p x a b =
      ∑ i : Fin n, ∑ r : PairRow, contributionAt k p x {a,b} i r := by
  have hn (i : Fin n) (r : PairRow) :
      Integrable (tagged k p x a b i r) (ladderMeasure (Option (Fin n)) (Gap n)) := by
    by_cases h : rowSite r k p i ∧ rowLabels r i = {a,b}
    · unfold tagged
      simp only [if_pos h]
      exact hi i r h.1
    · unfold tagged
      simp only [if_neg h]
      exact integrable_zero _ _ _
  have he : pairLog k p x a b =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)]
      fun w => ∑ i, ∑ r, tagged k p x a b i r w :=
    (ae_ladderMeasure _ _).mono fun w hw => tagged_sum hkp hpn hx hab w hw.1
  rw [pairContribution, integral_congr_ae he,
    integral_finset_sum univ (fun i _ => integrable_finset_sum univ (fun r _ => hn i r)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum univ (fun r _ => hn i r), mul_sum]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : rowSite r k p i ∧ rowLabels r i = {a,b}
  · simp only [tagged, contributionAt, if_pos h, rowValue, labeled_mul hab h.2]
  · simp [tagged, contributionAt, h]

private theorem split_face (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (hi : ∀ (i : Fin n) (r : PairRow), rowSite r k p i →
      Integrable (rowKernel r x i) (ladderMeasure (Option (Fin n)) (Gap n)))
    (S : Finset (Gap n)) :
    faceContribution n k p x S =
      (if S.card = 1 then ∑ a ∈ S, singleContribution n k p x a else 0) +
      ∑ i : Fin n, ∑ r : PairRow, contributionAt k p x S i r := by
  by_cases ht : S.card = 2
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp ht
    rw [face_pair hab, if_neg (by omega), zero_add, pair_rows hkp hpn hx hi hab]
  have hz (i : Fin n) (r : PairRow) : contributionAt k p x S i r = 0 := by
    refine if_neg fun h => ht ?_
    rw [← h.2]
    exact card_pair (row_distinct hkp hpn h.1)
  simp [faceContribution, ht, hz]

private theorem sum_singles_real (f : Gap n → ℝ) :
    (∑ S ∈ surfaces n, if S.card = 1 then ∑ a ∈ S, f a else 0) = ∑ a, f a := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ => {a}) (fun _ _ => by simp [surfaces])
    (fun _ _ _ _ h => singleton_inj.mp h) ?_ (fun _ _ => (sum_singleton _ _).symm)
  intro S h
  obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_filter.mp h).2
  exact ⟨a, mem_univ _, rfl⟩

private theorem sum_surfaces (k p : ℕ) (x : ℝ) (i : Fin n) (r : PairRow) :
    (∑ S ∈ surfaces n, contributionAt k p x S i r) =
      if rowSite r k p i then
        gapRate n k p (rowLeft r i) * gapRate n k p (rowRight r i) * rowValue r x i else 0 := by
  by_cases h : rowSite r k p i
  · have hm : rowLabels r i ∈ surfaces n := by
      simp [surfaces, rowLabels]
    rw [sum_eq_single_of_mem (f := fun S => contributionAt k p x S i r)
      (rowLabels r i) hm (fun S _ hs =>
      if_neg (fun he => hs he.2.symm))]
    simp [contributionAt, h]
  · simp [contributionAt, h]

/-- Sum the actual nonempty support contributions over single gaps
and the valid two-gap sites in the table. -/
theorem sector_rows (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (hi : ∀ (i : Fin n) (r : PairRow), rowSite r k p i →
      Integrable (rowKernel r x i) (ladderMeasure (Option (Fin n)) (Gap n))) :
    sectorBoundary n k p x =
      (∑ a : Gap n, singleContribution n k p x a) +
      ∑ i : Fin n, ∑ r : PairRow, if rowSite r k p i then
        gapRate n k p (rowLeft r i) * gapRate n k p (rowRight r i) * rowValue r x i else 0 := by
  simp only [sectorBoundary, split_face hkp hpn hx hi, sum_add_distrib, sum_singles_real]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_surfaces k p x i r

end LadderBox.OrderedGaps
end
