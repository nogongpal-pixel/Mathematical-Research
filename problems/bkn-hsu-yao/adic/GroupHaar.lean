/-
Model ID: GPT-6 (exact ID unavailable)
Compact openness and normalization of Haar measure for the integral subgroup.
-/
import GroupTest

noncomputable section
open MeasureTheory Metric TopologicalSpace Topology
namespace BKN.Five

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

private abbrev MatF := Matrix (Fin 2) (Fin 2) F

private lemma slClosed : IsClosedEmbedding (fun A : SL => (A : MatF)) := by
  have h : IsClosed {A : MatF | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact h.isClosedEmbedding_subtypeVal

local instance : T2Space SL := slClosed.isEmbedding.t2Space
local instance : SecondCountableTopology MatF :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → F))
local instance : LocallyCompactSpace MatF :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))
local instance : SecondCountableTopology SL := slClosed.isEmbedding.secondCountableTopology
local instance : LocallyCompactSpace SL := slClosed.locallyCompactSpace
local instance : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology

lemma groupSecondCountable : SecondCountableTopology G := inferInstance
lemma groupLocallyCompact : LocallyCompactSpace G := inferInstance
lemma groupT2 : T2Space G := inferInstance

private lemma integralEntries :
    {A : SL | atMost A 0} = (fun A : SL => (A : MatF)) ⁻¹'
      (closedBall (0 : F) 1).matrix := by
  ext A
  simp only [Set.mem_setOf_eq, atMost, pow_zero, Set.mem_preimage, Set.mem_matrix,
    mem_closedBall, dist_zero_right]

private lemma goodOpen : IsOpen {A : SL | good A} := by
  have ho : IsOpen {A : SL | atMost A 0} := by
    rw [integralEntries]
    exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).matrix.preimage
      slClosed.continuous
  exact ho.inter (ho.preimage continuous_inv)

private lemma goodCompact : IsCompact {A : SL | good A} := by
  have hc : IsCompact {A : SL | atMost A 0} := by
    rw [integralEntries]
    exact slClosed.isCompact_preimage (isCompact_closedBall _ _).matrix
  exact hc.inter_right (hc.isClosed.preimage continuous_inv)

private lemma unitsOpen : IsOpen {z : Fˣ | ‖(z : F)‖ = 1} := by
  have ho := (IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).preimage
    Units.continuous_val
  simpa only [sphere, Set.preimage_setOf_eq, dist_zero_right] using ho

private lemma unitsCompact : IsCompact {z : Fˣ | ‖(z : F)‖ = 1} := by
  apply Units.isEmbedding_val₀.isCompact_iff.mpr
  have he : Units.val '' {z : Fˣ | ‖(z : F)‖ = 1} = sphere (0 : F) 1 := by
    ext x
    rw [mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      have h : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
      exact ⟨Units.mk0 x h, hx, rfl⟩
  rw [he]
  exact isCompact_sphere _ _

lemma kOpen : IsOpen {g | K g} :=
  unitsOpen.prod (goodOpen.prod goodOpen)

lemma kCompact : IsCompact {g | K g} :=
  unitsCompact.prod (goodCompact.prod goodCompact)

private def kWindow : PositiveCompacts G :=
  ⟨⟨{g | K g}, kCompact⟩, by
    change (interior {g | K g}).Nonempty
    rw [kOpen.interior_eq]
    have h : atMost (1 : SL) 0 := by
      intro i j
      by_cases e : i = j <;> simp [e]
    have hg : good (1 : SL) := ⟨h, by rw [inv_one]; exact h⟩
    exact ⟨1, by change ‖(1:F)‖ = 1; simp, hg, hg⟩⟩

/-- Left Haar measure normalized by the integral compact open subgroup. -/
def groupHaar : Measure G := Measure.haarMeasure kWindow

lemma groupMass : groupHaar {g | K g} = 1 :=
  Measure.haarMeasure_self (K₀ := kWindow)

lemma groupLeft : groupHaar.IsMulLeftInvariant := by
  unfold groupHaar
  infer_instance

lemma groupSFinite : SFinite groupHaar := by
  unfold groupHaar
  infer_instance

end BKN.Five
#print axioms BKN.Five.kOpen
#print axioms BKN.Five.kCompact
#print axioms BKN.Five.groupMass
#print axioms BKN.Five.groupLeft
#print axioms BKN.Five.groupSFinite
