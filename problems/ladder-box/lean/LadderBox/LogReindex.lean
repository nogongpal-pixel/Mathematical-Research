import LadderBox.LogSectors
import LadderBox.GapChange
import LadderBox.GammaDominance

/-!
Reindexing the Schwinger variables. The normalized product measures are
ordinary product Lebesgue measures. This file puts the gamma coordinates
first, with the extra coordinate indexed by none, and tags each log or
gap coordinate by its array.
-/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory OrderedGaps
open scoped ENNReal

abbrev Times (n : ℕ) := Option (Fin (n+1)) → ℝ
abbrev Tagged (n : ℕ) := Gap (n+1) → ℝ
abbrev Reindexed (n : ℕ) := Times n × Tagged n

variable {n : ℕ}

def timeIndex (n : ℕ) : Fin (n+1) ⊕ Unit ≃ Option (Fin (n+1)) where
  toFun := Sum.elim some (fun _ => none)
  invFun := fun i => Option.elim i (Sum.inr ()) Sum.inl
  left_inv := by rintro (i|⟨⟩) <;> rfl
  right_inv := by rintro (_|i) <;> rfl

def logIndex (n : ℕ) : Fin (n+1) ⊕ Fin (n+1) ≃ Gap (n+1) where
  toFun := Sum.elim (fun i => (false,i)) (fun i => (true,i))
  invFun := fun x => if x.1 then .inr x.2 else .inl x.2
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨(_|_),i⟩ <;> rfl

def splitTimes (n : ℕ) : Times n ≃ᵐ V n × ℝ :=
  ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeIndex n)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Unit => ℝ))).trans
    ((MeasurableEquiv.refl (V n)).prodCongr (MeasurableEquiv.funUnique Unit ℝ))

def splitLogs (n : ℕ) : Tagged n ≃ᵐ V n × V n :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (logIndex n)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Fin (n+1) => ℝ))

theorem splitTimes_apply (t : Times n) : splitTimes n t = (t ∘ some,t none) := rfl

theorem splitLogs_apply (u : Tagged n) :
    splitLogs n u = (fun i => u (false,i),fun i => u (true,i)) := rfl

theorem splitTimes_preserving (n : ℕ) : MeasurePreserving (splitTimes n) volume volume := by
  have hu : MeasurePreserving ((MeasurableEquiv.refl (V n)).prodCongr
      (MeasurableEquiv.funUnique Unit ℝ)) volume volume :=
    (MeasurePreserving.id (volume : Measure (V n))).prod (volume_preserving_funUnique Unit ℝ)
  exact (((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (timeIndex n)).symm).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Unit => ℝ))).trans hu

theorem splitLogs_preserving (n : ℕ) : MeasurePreserving (splitLogs n) volume volume :=
  ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (logIndex n)).symm).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Fin (n+1) => ℝ))

def arrange (n : ℕ) : Reindexed n ≃ᵐ P n :=
  (((splitTimes n).prodCongr (splitLogs n)).trans MeasurableEquiv.prodComm).trans
    MeasurableEquiv.prodAssoc

theorem arrange_apply (z : Reindexed n) :
    arrange n z = (fun i => z.2 (false,i),fun i => z.2 (true,i),z.1 ∘ some,z.1 none) := rfl

theorem arrange_preserving (n : ℕ) : MeasurePreserving (arrange n) volume volume := by
  have hh : MeasurePreserving ((splitTimes n).prodCongr (splitLogs n)) volume volume :=
    (splitTimes_preserving n).prod (splitLogs_preserving n)
  have hs : MeasurePreserving
      (MeasurableEquiv.prodComm : ((V n × ℝ) × V n × V n) ≃ᵐ (V n × V n) × V n × ℝ)
      volume volume := Measure.measurePreserving_swap
  exact (hh.trans hs).trans volume_preserving_prodAssoc

def countTag (c : Counts n) : Bool → ℕ := fun b => if b then c.2.val else c.1.val

theorem countTag_le (c : Counts n) (b) : countTag c b ≤ n+1 := by
  cases b
  · exact Nat.le_of_lt_succ c.1.isLt
  · exact Nat.le_of_lt_succ c.2.isLt

def positiveTimes (n : ℕ) : Set (Times n) := Set.univ.pi fun _ => Set.Ioi 0

theorem arrange_preimage (c : Counts n) :
    (arrange n) ⁻¹' logPiece c = positiveTimes n ×ˢ logSector (countTag c) (n+1) := by
  ext z
  rw [Set.mem_preimage,arrange_apply,Set.mem_prod]
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,⟨h5,h6⟩,⟨h7,h8⟩⟩
    constructor
    · apply Set.mem_univ_pi.mpr
      rintro (_|i)
      · exact h4
      · exact h3 i
    · rintro (_|_)
      · exact ⟨h1,h5,h6⟩
      · exact ⟨h2,h7,h8⟩
  · rintro ⟨ht,hg⟩
    have hv : ∀ i, 0 < z.1 i := Set.mem_univ_pi.mp ht
    exact ⟨⟨(hg false).1,(hg true).1,fun i => hv (some i),hv none⟩,
      (hg false).2,(hg true).2⟩

theorem arrange_restricted (c : Counts n) :
    MeasurePreserving (arrange n)
      ((positiveOrthant (Option (Fin (n+1)))).prod
        (volume.restrict (logSector (countTag c) (n+1)))) (volume.restrict (logPiece c)) := by
  have ha := (arrange_preserving n).restrict_preimage_emb (arrange n).measurableEmbedding
    (logPiece c)
  rw [arrange_preimage, Measure.volume_eq_prod, ← Measure.prod_restrict] at ha
  rw [positiveOrthant, ← Measure.restrict_pi_pi]
  exact ha

end LadderBox.Ordered
