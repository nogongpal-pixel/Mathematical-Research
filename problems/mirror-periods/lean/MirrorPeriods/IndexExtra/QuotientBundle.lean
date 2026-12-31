module

public import MirrorPeriods.IndexExtra.Transport

/-!
# The tangent bundle on the free open quotient
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ}

/-- The open part of the projective quotient with at most one zero coordinate. -/
def OpenPoint (n : ℕ) :=
  {q : QuotientPoints n // ∃ x : Cone n, OffPairs x.coord ∧ quotientPoint x = q}

noncomputable def openPoint (x : Cone n) (hx : OffPairs x.coord) : OpenPoint n :=
  ⟨quotientPoint x,x,hx,rfl⟩

noncomputable def OpenPoint.rep (q : OpenPoint n) : Cone n :=
  Classical.choose q.property

theorem OpenPoint.off (q : OpenPoint n) : OffPairs q.rep.coord :=
  (Classical.choose_spec q.property).1

theorem OpenPoint.proj (q : OpenPoint n) : quotientPoint q.rep = q.val :=
  (Classical.choose_spec q.property).2

theorem OpenPoint.eq (q : OpenPoint n) : openPoint q.rep q.off = q :=
  Subtype.ext q.proj

theorem open_point_exists (hn : 2 ≤ n) : Nonempty (OpenPoint n) := by
  obtain ⟨x,hx⟩ := free_point hn
  exact ⟨openPoint x hx⟩

noncomputable def toRepresentative (x : Cone n) (hx : OffPairs x.coord) :
    Transport x (openPoint x hx).rep :=
  Classical.choice ((quotientPoint_eq x _).mp (openPoint x hx).proj)

/-- At a point the quotient tangent space is computed with one choice of
lift. Every other lift gives a canonically isomorphic tangent space. -/
abbrev QuotientTangent (q : OpenPoint n) := ProjectiveTangent q.rep

theorem quotient_tangent_dim (hn : 2 ≤ n) (q : OpenPoint n) :
    Module.finrank ℂ (QuotientTangent q) = n := projective_tangent_dim hn _

noncomputable def quotientDerivative (x : Cone n) (hx : OffPairs x.coord) :
    ProjectiveTangent x ≃ₗ[ℂ] QuotientTangent (openPoint x hx) :=
  (toRepresentative x hx).equiv

abbrev QuotientValues (n k : ℕ) := ∀ q : OpenPoint n, Blocks q.rep k → ℂ

noncomputable def pullback (F : QuotientValues n k) : TensorValues n k :=
  fun x hx v => F (openPoint x hx) ((toRepresentative x hx).blocks v)

noncomputable def downstairs (T : TensorValues n k) : QuotientValues n k :=
  fun q => T q.rep q.off

theorem pullback_eq (hn : 2 ≤ n) (F : QuotientValues n k) (q : OpenPoint n)
    (x : Cone n) (hx : OffPairs x.coord) (t : Transport x q.rep) (v : Blocks x k) :
    pullback F x hx v = F q (t.blocks v) := by
  have h : q = openPoint x hx := Subtype.ext
    (q.proj.symm.trans ((quotientPoint_eq x q.rep).mpr ⟨t⟩))
  subst q
  rw [pullback,Transport.same hn hx (toRepresentative x hx) t]

theorem pullback_rep (hn : 2 ≤ n) (F : QuotientValues n k) (q : OpenPoint n)
    (v : Blocks q.rep k) : pullback F q.rep q.off v = F q v := by
  rw [pullback_eq hn F q _ _ (Transport.identity _),Transport.blocks_identity]

theorem pullback_invariant (hn : 2 ≤ n) (F : QuotientValues n k) :
    OrbitInvariant (pullback F) := by
  intro x y t hx v
  let s := toRepresentative y (t.off hx)
  rw [pullback_eq hn F _ _ _ (s.comp t),Transport.blocks_comp]
  rfl

theorem pullback_downstairs (T : TensorValues n k) (hT : OrbitInvariant T) :
    pullback (downstairs T) = T := by
  funext x hx v
  exact hT x _ (toRepresentative x hx) hx v

theorem downstairs_pullback (hn : 2 ≤ n) (F : QuotientValues n k) :
    downstairs (pullback F) = F :=
  funext fun q => funext fun v => pullback_rep hn F q v

theorem pullback_injective (hn : 2 ≤ n) : Function.Injective (pullback (n := n) (k := k)) :=
  Function.LeftInverse.injective (downstairs_pullback hn)

theorem descends_iff (hn : 2 ≤ n) (T : TensorValues n k) :
    (∃! F : QuotientValues n k, pullback F = T) ↔
      GradingInvariant T ∧ DiagonalInvariant T := by
  rw [← orbitInvariant_iff hn]
  constructor
  · rintro ⟨F,rfl,_⟩
    exact pullback_invariant hn F
  intro h
  exact ⟨downstairs T,pullback_downstairs T h,
    fun F hF => pullback_injective hn (hF.trans (pullback_downstairs T h).symm)⟩

theorem BlockAlternating.transport {x y : Cone n} (t : Transport x y)
    {f : Blocks y k → ℂ} (h : BlockAlternating f) :
    BlockAlternating (fun v => f (t.blocks v)) := by
  intro v i
  obtain ⟨A,hA⟩ := h (t.blocks v) i
  refine ⟨A.compLinearMap t.push,?_⟩
  intro w
  have he : t.blocks (Function.update v i w) =
      Function.update (t.blocks v) i (fun j => t.push (w j)) := by
    funext j l
    by_cases hj : j=i
    · subst j; simp [Transport.blocks]
    simp [Transport.blocks,hj]
  change f (t.blocks (Function.update v i w)) = _
  rw [he,hA]; rfl

/-- Algebraic k-canonical forms on the free quotient. The second condition
tests regularity in the covering coordinates, using local polynomial fractions. -/
structure RegularForm (F : QuotientValues n k) : Prop where
  alternating : ∀ q, BlockAlternating (F q)
  regular : ∀ v : FieldBlocks n k, ∃ a : Cone n → ℂ, LocallyRegular a ∧
    ∀ x hx, a x = pullback F x hx (fieldBlocksAt v x)

theorem regular_pullback_iff (hn : 2 ≤ n) (F : QuotientValues n k) :
    RegularForm F ↔ RegularTensor (pullback F) := by
  constructor
  · intro h
    exact ⟨fun x hx => (h.alternating _).transport (toRepresentative x hx),h.regular⟩
  intro h
  refine ⟨?_,h.regular⟩
  intro q
  rw [← downstairs_pullback hn F]
  exact h.alternating _ _

theorem regular_descends_iff (hn : 2 ≤ n) (T : TensorValues n k) :
    (∃! F : QuotientValues n k, RegularForm F ∧ pullback F = T) ↔
      RegularTensor T ∧ GradingInvariant T ∧ DiagonalInvariant T := by
  rw [← descends_iff hn]
  constructor
  · rintro ⟨F,⟨hF,rfl⟩,_⟩
    exact ⟨(regular_pullback_iff hn F).mp hF,F,rfl,fun _ h => pullback_injective hn h⟩
  rintro ⟨hT,F,rfl,hu⟩
  exact ⟨F,⟨(regular_pullback_iff hn _).mpr hT,rfl⟩,fun G hG => hu G hG.2⟩

def NowhereVanishing (F : QuotientValues n k) : Prop :=
  ∀ q : OpenPoint n, ∃ v, F q v ≠ 0

theorem NowhereVanishing.nonzero {F : QuotientValues n k}
    (h : NowhereVanishing F) (hn : 2 ≤ n) : F ≠ 0 := by
  obtain ⟨q⟩ := open_point_exists hn
  obtain ⟨v,hv⟩ := h q
  exact fun he => hv (congrFun (congrFun he q) v)

end MirrorPeriods.Index
