module

public import MirrorPeriods.IndexExtra.QuotientRegular
public import MirrorPeriods.IndexExtra.CanonicalPower

/-!
# Sections of canonical powers over an arbitrary quotient open
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T : Set (QuotientPoints n)} {F G : QuotientValues n k}

/-- Sections of the direct image from the free locus. Off the given open
the values of the representative are immaterial. -/
structure PowerRegular (S : Set (QuotientPoints n)) (F : QuotientValues n k) : Prop where
  alternating : ∀ q : OpenPoint n, q.val ∈ S → BlockAlternating (F q)
  regular : ∀ v : FieldBlocks n k, ∃ a : Cone n → ℂ, RegOn (freeCone n ∩ above S) a ∧
    ∀ x hx, x ∈ above S → a x = pullback F x hx (fieldBlocksAt v x)

noncomputable def multiplyForm (a : QuotientPoints n → ℂ) (F : QuotientValues n k) :
    QuotientValues n k := fun q v => a q.val * F q v

theorem pullback_multiply (a : QuotientPoints n → ℂ) (F : QuotientValues n k)
    (x : Cone n) (hx : OffPairs x.coord) (v : Blocks x k) :
    pullback (multiplyForm a F) x hx v = a (quotientPoint x) * pullback F x hx v := rfl

theorem RegularForm.power (h : RegularForm F) (S : Set (QuotientPoints n)) :
    PowerRegular S F := by
  refine ⟨fun q _ => h.alternating q,?_⟩
  intro v
  obtain ⟨a,ha,he⟩ := h.regular v
  exact ⟨a,RegOn.mono ha Set.inter_subset_left,fun x hx _ => he x hx⟩

theorem power_univ : PowerRegular Set.univ F ↔ RegularForm F := by
  refine ⟨?_,fun h => h.power _⟩
  intro h
  refine ⟨fun q => h.alternating q (Set.mem_univ _),?_⟩
  intro v
  obtain ⟨a,ha,he⟩ := h.regular v
  exact ⟨a,ha.mono (fun _ hu => ⟨hu,Set.mem_univ _⟩),fun x hx => he x hx (Set.mem_univ _)⟩

theorem PowerRegular.mono (h : PowerRegular T F) (hST : S ⊆ T) :
    PowerRegular S F := by
  refine ⟨fun q hq => h.alternating q (hST hq),?_⟩
  intro v
  obtain ⟨a,ha,he⟩ := h.regular v
  exact ⟨a,ha.mono (Set.inter_subset_inter Set.Subset.rfl (above_mono hST)),
    fun x hx hy => he x hx (above_mono hST hy)⟩

theorem power_zero (S : Set (QuotientPoints n)) (k : ℕ) :
    PowerRegular S (0 : QuotientValues n k) := by
  constructor
  · intro q _ v i
    exact ⟨0,fun _ => rfl⟩
  exact fun _ => ⟨_,reg_constant _ 0,fun _ _ _ => rfl⟩

theorem PowerRegular.add (hF : PowerRegular S F) (hG : PowerRegular S G) :
    PowerRegular S (F + G) := by
  constructor
  · intro q hq v i
    obtain ⟨A,hA⟩ := hF.alternating q hq v i
    obtain ⟨B,hB⟩ := hG.alternating q hq v i
    exact ⟨A+B,fun w => congrArg₂ (·+·) (hA w) (hB w)⟩
  intro v
  obtain ⟨a,ha,he⟩ := hF.regular v
  obtain ⟨b,hb,hf⟩ := hG.regular v
  exact ⟨_,ha.add hb,fun x hx hy => congrArg₂ (·+·) (he x hx hy) (hf x hx hy)⟩

theorem PowerRegular.multiply (hF : PowerRegular S F) {a : QuotientPoints n → ℂ}
    (ha : ScalarRegular S a) : PowerRegular S (multiplyForm a F) := by
  constructor
  · intro q hq v i
    obtain ⟨A,hA⟩ := hF.alternating q hq v i
    exact ⟨a q.val • A,fun w => congrArg (a q.val * ·) (hA w)⟩
  intro v
  obtain ⟨b,hb,he⟩ := hF.regular v
  have hh : RegOn (freeCone n ∩ above S) (fun x => a (quotientPoint x)) :=
    RegOn.mono ha Set.inter_subset_right
  exact ⟨_,hh.mul hb,fun x hx hy => congrArg (a (quotientPoint x) * ·) (he x hx hy)⟩

theorem PowerRegular.congr (hF : PowerRegular S F)
    (h : ∀ q : OpenPoint n, q.val ∈ S → F q = G q) : PowerRegular S G := by
  constructor
  · intro q hq
    rw [← h q hq]
    exact hF.alternating q hq
  intro v
  obtain ⟨a,ha,he⟩ := hF.regular v
  refine ⟨a,ha,?_⟩
  intro x hx hy
  rw [he x hx hy,pullback,pullback,h (openPoint x hx) hy]

/-- Local nowhere-vanishing on the part of the given open in the free locus. -/
def FrameOn (S : Set (QuotientPoints n)) (G : QuotientValues n k) : Prop :=
  ∀ q : OpenPoint n, q.val ∈ S → ∃ v, G q v ≠ 0

theorem NowhereVanishing.frameOn (h : NowhereVanishing G) (S : Set (QuotientPoints n)) :
    FrameOn S G := fun q _ => h q

theorem PowerRegular.point_ratio (hF : PowerRegular S F)
    (hG : PowerRegular S G) (h : FrameOn S G) (hn : 2 ≤ n) :
    ∃ a : OpenPoint n → ℂ, ∀ q : OpenPoint n, q.val ∈ S →
      ∀ v, F q v = a q * G q v := by
  apply Classical.axiomOfChoice (r := fun q c => q.val ∈ S → ∀ v, F q v = c * G q v)
  intro q
  by_cases hq : q.val ∈ S
  · obtain ⟨a,ha,_⟩ := (hF.alternating q hq).coefficient hn
    obtain ⟨b,hb,_⟩ := (hG.alternating q hq).coefficient hn
    obtain ⟨v,hv⟩ := h q hq
    have hne : b ≠ 0 := left_ne_zero_of_mul ((hb v) ▸ hv)
    refine ⟨a/b,?_⟩
    intro _ w
    rw [ha w,hb w,← mul_assoc,div_mul_cancel₀ _ hne]
  exact ⟨0,fun hx => (hq hx).elim⟩

theorem FrameOn.test (h : FrameOn S G) (hn : 2 ≤ n)
    (x : Cone n) (hx : OffPairs x.coord) (hy : x ∈ above S) :
    ∃ V : FieldBlocks n k, pullback G x hx (fieldBlocksAt V x) ≠ 0 := by
  obtain ⟨v,hv⟩ := h (openPoint x hx) hy
  obtain ⟨w,hw⟩ := (toRepresentative x hx).blocks_surjective v
  refine ⟨liftBlocks hn x w,?_⟩
  rw [fieldBlocksAt_lift,pullback,hw]
  exact hv

theorem PowerRegular.restricted_ratio (hF : PowerRegular S F)
    (hG : PowerRegular S G) (h : FrameOn S G) (hn : 2 ≤ n)
    {a : OpenPoint n → ℂ} (he : ∀ q : OpenPoint n, q.val ∈ S →
      ∀ v, F q v = a q * G q v) : RestrictedScalar S a := by
  classical
  let b : Cone n → ℂ := fun x => if hx : OffPairs x.coord then a (openPoint x hx) else 0
  have hb (x : Cone n) (hx : OffPairs x.coord) : b x = a (openPoint x hx) := by
    simp [b,hx]
  refine ⟨b,?_,fun x hx _ => hb x hx⟩
  rintro x ⟨hx,hy⟩
  obtain ⟨V,hV⟩ := h.test hn x hx hy
  obtain ⟨f,hf,hf'⟩ := hF.regular V
  obtain ⟨g,hg,hg'⟩ := hG.regular V
  apply fraction_of_multiple (x := x) (s := freeCone n ∩ above S) ⟨hx,hy⟩ hg hf
  · rw [hg' x hx hy]
    exact hV
  rintro y ⟨h'y,h''y⟩
  rw [hb y h'y,hf' _ h'y h''y,hg' _ h'y h''y]
  exact (he (openPoint y h'y) h''y _).symm

/-- Every frame on the free part generates all sections over the entire
quotient open, including the removed strata. -/
theorem PowerRegular.divide (hF : PowerRegular S F)
    (hG : PowerRegular S G) (h : FrameOn S G) (hn : 2 ≤ n)
    (hS : QuotientOpen S) :
    ∃ b : QuotientPoints n → ℂ, ScalarRegular S b ∧
      ∀ q : OpenPoint n, q.val ∈ S → F q = multiplyForm b G q := by
  obtain ⟨a,ha⟩ := hF.point_ratio hG h hn
  obtain ⟨b,hb,he⟩ := (hF.restricted_ratio hG h hn ha).extend hn hS
  refine ⟨b,hb,?_⟩
  intro q hq
  funext v
  rw [multiplyForm,he q hq,ha q hq]

end MirrorPeriods.Index
