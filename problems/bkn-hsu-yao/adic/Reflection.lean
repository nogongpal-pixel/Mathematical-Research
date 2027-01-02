/-
Model ID: GPT-6 (exact ID unavailable)
The finite-dimensional counting step for a stabilizing reflection.
Each index denotes a projected orbit. J consists of the agreeing pairs
and B of the pairs with different chamber signs. Other indices are fixed.
-/
import Artin

noncomputable section
open Finset Module
namespace BKN.Reflection
variable {ι E : Type} [DecidableEq ι] [Fintype ι] [AddCommGroup E] [Module ℝ E]
set_option maxHeartbeats 600000

def coeff (B : Finset ι) (u v : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ B then u i - v i else u i + v i

def CanDelete (J B : Finset ι) (h : ι → ℝ) (β : ι → E) (x : E) : Prop :=
  ∀ D : Finset ι, D ⊆ J → D.card ≤ 1 → ∃ u v : ι → ℝ,
    (∀ i, 0 < u i) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i ∈ D, v i = 0) ∧
    (∑ i, coeff B u v i • β i) = x ∧
    (∑ i ∈ J, h i * (u i - v i)) + (∑ i ∈ B, h i * (u i + v i)) = 0

/-- The total number of walls is the number of projected orbits plus
the number of pairs. The dimension of the fixed hyperplane is one less
than the ambient dimension. Under the wall bound, no pair can disagree. -/
theorem same_sign {J B : Finset ι} {h : ι → ℝ} {β : ι → E} {x : E}
    (dis : Disjoint J B) (pos : ∀ i, 0 < h i)
    (span : Submodule.span ℝ (Set.range β) = ⊤)
    (bound : Fintype.card ι + J.card + B.card ≤ finrank ℝ E + 3)
    (del : CanDelete J B h β x) : B = ∅ := by
  by_contra hb
  have bpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hb)
  have bd := finrank_range_le_card (R := ℝ) β
  rw [Set.finrank, span, finrank_top] at bd
  have aux : ∀ u v : ι → ℝ, (∀ i, 0 < u i) → (∀ i, 0 ≤ v i) →
      0 < ∑ i ∈ B, h i * (u i + v i) :=
    fun u v up vp => Finset.sum_pos (fun i _ =>
      mul_pos (pos i) (add_pos_of_pos_of_nonneg (up i) (vp i)))
        (Finset.nonempty_iff_ne_empty.mpr hb)
  have jpos : 2 ≤ J.card := by
    by_contra! small
    obtain ⟨u,v,hu,hv,hD,_,hbal⟩ := del J Subset.rfl (Nat.le_of_lt_succ small)
    have zero : 0 ≤ ∑ i ∈ J, h i * (u i - v i) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (pos i).le
        (sub_nonneg.mpr ((hD i hi).trans_le (hu i).le))
    exact (add_pos_of_nonneg_of_pos zero (aux u v hu hv)).ne' hbal
  have dim : Fintype.card ι = finrank ℝ E := by omega
  have indep := linearIndependent_of_top_le_span_of_card_eq_finrank span.ge dim
  obtain ⟨i,j,ij,eq⟩ := Finset.card_eq_two.mp (show J.card = 2 by omega)
  have mi : i ∈ J := eq.symm ▸ Finset.mem_insert_self i {j}
  have mj : j ∈ J := eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  obtain ⟨u,v,hu,hv,hD,huv,bal⟩ :=
    del {i} (Finset.singleton_subset_iff.mpr mi) (card_singleton i).le
  obtain ⟨a,b,ha,hb',hD',hab,bal'⟩ :=
    del {j} (Finset.singleton_subset_iff.mpr mj) (card_singleton j).le
  have key := Fintype.linearIndependent_iffₛ.mp indep _ _ (huv.trans hab.symm)
  have hi := key i
  have hj := key j
  have vi := hD i (Finset.mem_singleton_self i)
  have bj := hD' j (Finset.mem_singleton_self j)
  simp only [coeff, if_neg (Finset.disjoint_left.mp dis mi),
    if_neg (Finset.disjoint_left.mp dis mj), vi, bj, add_zero] at hi hj
  rw [eq, Finset.sum_pair ij, vi, hi] at bal
  rw [eq, Finset.sum_pair ij, bj, ← hj] at bal'
  linarith only [bal, bal', aux u v hu hv, aux a b ha hb',
    mul_pos (pos i) (ha i), mul_pos (pos j) (hu j)]

end BKN.Reflection
#print axioms BKN.Reflection.same_sign
