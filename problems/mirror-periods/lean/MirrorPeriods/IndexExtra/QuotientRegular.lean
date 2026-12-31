module

public import MirrorPeriods.IndexExtra.OpenHartogs
public import MirrorPeriods.IndexExtra.QuotientBundle

/-!
# Regular functions on arbitrary quotient opens
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ} {S T : Set (QuotientPoints n)}

def above (S : Set (QuotientPoints n)) : Set (Cone n) := quotientPoint ⁻¹' S

def QuotientOpen (S : Set (QuotientPoints n)) : Prop := ConeOpen (above S)

/-- Regularity in the quotient structure sheaf, by regularity of the
invariant pullback to the punctured cone. -/
def ScalarRegular (S : Set (QuotientPoints n)) (a : QuotientPoints n → ℂ) : Prop :=
  RegOn (above S) (fun x => a (quotientPoint x))

def openLocus (n : ℕ) : Set (QuotientPoints n) :=
  Set.range (fun q : OpenPoint n => q.val)

theorem quotientPoint_surjective (n : ℕ) : Function.Surjective (quotientPoint (n := n)) := by
  intro q
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨x,rfl⟩ := point_surjective n y
  exact ⟨x,rfl⟩

theorem above_univ (n : ℕ) : above (n := n) Set.univ = Set.univ := rfl

theorem above_inter (S T : Set (QuotientPoints n)) :
    above (S ∩ T) = above S ∩ above T := rfl

theorem above_mono (h : S ⊆ T) : above S ⊆ above T := Set.preimage_mono h

theorem above_openLocus (n : ℕ) : above (openLocus n) = freeCone n := by
  ext x
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨t⟩ := (quotientPoint_eq q.rep x).mp (hq.symm.trans q.proj.symm)
    exact t.off q.off
  intro hx
  exact ⟨openPoint x hx,rfl⟩

theorem quotientOpen_univ : QuotientOpen (Set.univ : Set (QuotientPoints n)) :=
  coneOpen_univ

theorem quotientOpen_locus : QuotientOpen (openLocus n) := by
  rw [QuotientOpen,above_openLocus]; exact coneOpen_free

theorem QuotientOpen.inter (hs : QuotientOpen S) (ht : QuotientOpen T) :
    QuotientOpen (S ∩ T) := ConeOpen.inter hs ht

theorem QuotientOpen.sUnion {A : Set (Set (QuotientPoints n))}
    (h : ∀ S ∈ A, QuotientOpen S) : QuotientOpen (⋃₀ A) := by
  rintro x ⟨S,hS,hx⟩
  obtain ⟨d,hd,he⟩ := h S hS x hx
  exact ⟨d,hd,he.trans (above_mono (Set.subset_sUnion_of_mem hS))⟩

@[instance_reducible] def quotientTopology (n : ℕ) : TopologicalSpace (QuotientPoints n) where
  IsOpen := QuotientOpen
  isOpen_univ := quotientOpen_univ
  isOpen_inter _ _ := QuotientOpen.inter
  isOpen_sUnion _ := QuotientOpen.sUnion

theorem move_point (u : ℂˣ) (g : Diagonal n) (hg : project n g ∈ restricted n)
    (x : Cone n) : quotientPoint (u • g • x) = quotientPoint x :=
  (quotientPoint_eq _ _).mpr ⟨(Transport.scale _ u).comp (Transport.diagonal x g hg)⟩

theorem move_above (u : ℂˣ) (g : Diagonal n) (hg : project n g ∈ restricted n) :
    Set.MapsTo (fun x => u • g • x) (above S) (above S) := by
  intro x hx
  change quotientPoint (u • g • x) ∈ S
  rw [move_point u g hg]
  exact hx

theorem RegOn.move {b : Cone n → ℂ} (hb : RegOn (above S) b)
    (u : ℂˣ) (g : Diagonal n) (hg : project n g ∈ restricted n) :
    RegOn (above S) (fun x => b (u • g • x)) := by
  refine hb.translate (f := scaling n u * representation n g) ?_ (move_above u g hg)
  intro x
  rw [translate_mul]; rfl

theorem invariant_extension (hn : 2 ≤ n) (hS : QuotientOpen S)
    {a : OpenPoint n → ℂ} {b : Cone n → ℂ} (hb : RegOn (above S) b)
    (h : ∀ x hx, x ∈ above S → b x = a (openPoint x hx)) :
    ∀ x ∈ above S, ∀ y, quotientPoint y = quotientPoint x → b y = b x := by
  intro x hx y he
  obtain ⟨t⟩ := (quotientPoint_eq _ _).mp he
  obtain ⟨u,g,hg,rfl⟩ := t.decompose
  refine ConeOpen.unique hS hn (hb.move u g hg) hb ?_ x hx
  rintro z ⟨hz,hzS⟩
  have hu : OffPairs (u • g • z).coord := (OffPairs.linear hz g).scale u
  rw [h _ hu (move_above u g hg hzS),h _ hz hzS]
  exact congrArg a (Subtype.ext (move_point u g hg z))

/-- Scalar sections on the intersection of a quotient open with the free locus. -/
def RestrictedScalar (S : Set (QuotientPoints n)) (a : OpenPoint n → ℂ) : Prop :=
  ∃ b : Cone n → ℂ, RegOn (freeCone n ∩ above S) b ∧
    ∀ x hx, x ∈ above S → b x = a (openPoint x hx)

theorem ScalarRegular.restrict {a : QuotientPoints n → ℂ} (ha : ScalarRegular S a) :
    RestrictedScalar S (fun q => a q.val) :=
  ⟨_,RegOn.mono ha Set.inter_subset_right,fun _ _ _ => rfl⟩

/-- Hartogs extension of a scalar from the free quotient. -/
theorem RestrictedScalar.extend (hn : 2 ≤ n) (hS : QuotientOpen S)
    {a : OpenPoint n → ℂ} (ha : RestrictedScalar S a) :
    ∃ c : QuotientPoints n → ℂ, ScalarRegular S c ∧
      ∀ q : OpenPoint n, q.val ∈ S → c q.val = a q := by
  obtain ⟨b,hb,h⟩ := ha
  obtain ⟨f,hf,hfb⟩ := ConeOpen.extend hS hn hb
  have hfa (x : Cone n) (hx : OffPairs x.coord) (hs : x ∈ above S) :
      f x = a (openPoint x hx) := (hfb x ⟨hx,hs⟩).trans (h x hx hs)
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice (quotientPoint_surjective n)
  have hfr (x : Cone n) (hx : x ∈ above S) : f (r (quotientPoint x)) = f x :=
    invariant_extension hn hS hf hfa x hx _ (hr _)
  refine ⟨fun q => f (r q),hf.congr (fun x hx => (hfr x hx).symm),?_⟩
  intro q hq
  have hs : q.rep ∈ above S := show quotientPoint q.rep ∈ S from q.proj.symm ▸ hq
  have ht := hfr q.rep hs
  rw [q.proj,hfa q.rep q.off hs,q.eq] at ht
  exact ht

variable {a b : QuotientPoints n → ℂ}

theorem ScalarRegular.unique (hn : 2 ≤ n) (hS : QuotientOpen S)
    (ha : ScalarRegular S a) (hb : ScalarRegular S b)
    (h : ∀ q : OpenPoint n, q.val ∈ S → a q.val = b q.val) :
    ∀ q ∈ S, a q = b q := by
  intro q hq
  obtain ⟨x,rfl⟩ := quotientPoint_surjective n q
  exact ConeOpen.unique hS hn ha hb (fun y hy => h (openPoint y hy.1) hy.2) x hq

theorem ScalarRegular.mono (ha : ScalarRegular S a) (h : T ⊆ S) :
    ScalarRegular T a := RegOn.mono ha (above_mono h)

theorem ScalarRegular.congr (ha : ScalarRegular S a) (h : ∀ q ∈ S, a q = b q) :
    ScalarRegular S b := RegOn.congr ha fun x hx => h (quotientPoint x) hx

theorem ScalarRegular.add (ha : ScalarRegular S a) (hb : ScalarRegular S b) :
    ScalarRegular S (fun q => a q + b q) := RegOn.add ha hb

theorem ScalarRegular.mul (ha : ScalarRegular S a) (hb : ScalarRegular S b) :
    ScalarRegular S (fun q => a q * b q) := RegOn.mul ha hb

theorem scalar_constant (S : Set (QuotientPoints n)) (c : ℂ) :
    ScalarRegular S (fun _ => c) := reg_constant _ c

end MirrorPeriods.Index
