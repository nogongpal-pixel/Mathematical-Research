module

public import MirrorPeriods.IndexExtra.OrbitAverage

/-!
# Local frames of every power on the free quotient
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {j : Coord n} {a : Cone n → ℂ} {S : Set (QuotientPoints n)}

noncomputable def tensorOf (k : ℕ) (a : Cone n → ℂ) : TensorValues n k :=
  fun x _ v => a x * volumePower x v

noncomputable def formOf (k : ℕ) (a : Cone n → ℂ) : QuotientValues n k :=
  downstairs (tensorOf k a)

theorem twisted_pullback (hn : 2 ≤ n) (ha : Twisted k a) :
    pullback (formOf k a) = tensorOf k a := by
  apply pullback_downstairs
  rw [orbitInvariant_iff hn]
  constructor
  · intro x hx u v
    rw [tensorOf,tensorOf,ha.scale,scale_volumePower]
  intro x hx g hg v
  rw [tensorOf,tensorOf,diagonal_volumePower,← mul_assoc,ha.linear g hg]

theorem twisted_regular (hn : 2 ≤ n) (ha : Twisted k a)
    (hr : RegOn (coordChart j) a) : PowerRegular (frameOpen j a) (formOf k a) := by
  constructor
  · intro q _
    exact block_volume (a q.rep)
  intro v
  have hs : freeCone n ∩ above (frameOpen j a) ⊆ coordChart j := by
    rw [ha.above]
    exact fun _ h => h.2.2.1
  have hv : RegOn (freeCone n) (fun x => volumePower x (fieldBlocksAt v x)) :=
    (regular_volumePower hn v).local hn
  refine ⟨_,(hr.mono hs).mul (hv.mono Set.inter_subset_left),?_⟩
  intro x hx _
  rw [twisted_pullback hn ha,tensorOf]

theorem twisted_frame (hn : 2 ≤ n) (ha : Twisted k a) (j : Coord n) :
    FrameOn (frameOpen j a) (formOf k a) := by
  intro q hq
  have hs : q.rep ∈ above (frameOpen j a) := by
    change quotientPoint q.rep ∈ frameOpen j a
    rw [q.proj]
    exact hq
  rw [ha.above] at hs
  exact ⟨fun _ => tangentBasis hn q.rep,mul_ne_zero hs.2.2 (volumePower_basis hn q.rep k)⟩

/-- All points on the free open quotient have neighborhoods where a regular
k-canonical form trivializes the line, for every k. -/
theorem local_generator (hn : 2 ≤ n) (k : ℕ) (q : OpenPoint n) :
    ∃ T : Set (QuotientPoints n), QuotientOpen T ∧ q.val ∈ T ∧ T ⊆ openLocus n ∧
      ∃ F : QuotientValues n k, PowerRegular T F ∧ FrameOn T F := by
  obtain ⟨i,hi⟩ := q.off
  obtain ⟨j,hj,hw⟩ := primitive_off i
  have hx : q.rep ∈ coordChart j := hi j hj
  obtain ⟨a,ha,hr,hx'⟩ := twisted_exists hn k hw hx q.off
  refine ⟨_,ha.isOpen hr,?_,frameOpen_sub j a,_,twisted_regular hn ha hr,twisted_frame hn ha j⟩
  exact ⟨q.rep,⟨q.off,hx,hx'⟩,q.proj⟩

theorem generator_in (hn : 2 ≤ n) (k : ℕ) (hS : QuotientOpen S)
    (q : OpenPoint n) (hq : q.val ∈ S) :
    ∃ T : Set (QuotientPoints n), QuotientOpen T ∧ q.val ∈ T ∧ T ⊆ S ∧ T ⊆ openLocus n ∧
      ∃ F : QuotientValues n k, PowerRegular T F ∧ FrameOn T F := by
  obtain ⟨T,hT,ht,hU,F,hF,hr⟩ := local_generator hn k q
  exact ⟨S ∩ T,hS.inter hT,⟨hq,ht⟩,Set.inter_subset_left,Set.inter_subset_right.trans hU,
    F,hF.mono Set.inter_subset_right,hr.mono Set.inter_subset_right⟩

theorem locally_free (hn : 2 ≤ n) (k : ℕ) (q : OpenPoint n) :
    ∃ T : Set (QuotientPoints n), QuotientOpen T ∧ q.val ∈ T ∧ T ⊆ openLocus n ∧
      Nonempty (PowerIso T k) := by
  obtain ⟨T,hT,ht,hU,F,hF,hr⟩ := local_generator hn k q
  exact ⟨T,hT,ht,hU,⟨frameIso hn hF hr⟩⟩

end MirrorPeriods.Index
