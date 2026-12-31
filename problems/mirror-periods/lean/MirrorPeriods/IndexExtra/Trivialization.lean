module

public import MirrorPeriods.IndexExtra.SectionModules

/-!
# Triviality of the extended canonical power
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T : Set (QuotientPoints n)} {F G : QuotientValues n k}

noncomputable def frameMap (hG : PowerRegular S G) :
    scalarRing S →ₗ[scalarRing S] powerModule S k :=
  LinearMap.toSpanSingleton _ _ hG.section

theorem frameMap_apply (hG : PowerRegular S G) (a : scalarRing S)
    (q : OpenPart S) (v : Blocks q.val.rep k) :
    (frameMap hG a).val q v = a.val (baseOf q) * G q.val v := rfl

theorem frameMap_injective (hn : 2 ≤ n) (hS : QuotientOpen S)
    (hG : PowerRegular S G) (h : FrameOn S G) : Function.Injective (frameMap hG) := by
  intro a b he
  obtain ⟨f,hf,hf'⟩ := scalar_rep a
  obtain ⟨g,hg,hg'⟩ := scalar_rep b
  have he' (q : OpenPoint n) (hq : q.val ∈ S) : f q.val = g q.val := by
    obtain ⟨v,hv⟩ := h q hq
    have ht := congrArg (fun A : powerModule S k => A.val ⟨q,hq⟩ v) he
    change (frameMap hG a).val ⟨q,hq⟩ v = (frameMap hG b).val ⟨q,hq⟩ v at ht
    rw [frameMap_apply,frameMap_apply,hf',hg'] at ht
    exact mul_right_cancel₀ hv ht
  apply Subtype.ext
  funext q
  rw [hf',hg',ScalarRegular.unique hn hS hf hg he' _ q.property]

theorem frameMap_surjective (hn : 2 ≤ n) (hS : QuotientOpen S)
    (hG : PowerRegular S G) (h : FrameOn S G) : Function.Surjective (frameMap hG) := by
  intro f
  obtain ⟨F,hF,he⟩ := power_rep f
  obtain ⟨b,hb,hb'⟩ := hF.divide hG h hn hS
  refine ⟨hb.section,Subtype.ext ?_⟩
  funext q
  rw [he,hb' _ q.property]; rfl

noncomputable def frameEquiv (hn : 2 ≤ n) (hS : QuotientOpen S)
    (hG : PowerRegular S G) (h : FrameOn S G) :
    scalarRing S ≃ₗ[scalarRing S] powerModule S k :=
  LinearEquiv.ofBijective (frameMap hG)
    ⟨frameMap_injective hn hS hG h,frameMap_surjective hn hS hG h⟩

/-- A trivialization consists of linear isomorphisms on *all* opens,
compatible with restriction. The base may include the deleted strata. -/
structure PowerIso (S : Set (QuotientPoints n)) (k : ℕ) where
  iso : ∀ T : Set (QuotientPoints n), QuotientOpen T → T ⊆ S →
    scalarRing T ≃ₗ[scalarRing T] powerModule T k
  natural : ∀ T R hT hR hTS (hRT : R ⊆ T) (a : scalarRing T),
    restrictPower hRT k (iso T hT hTS a) =
      iso R hR (hRT.trans hTS) (restrictScalar hRT a)

theorem FrameOn.mono (h : FrameOn S G) (ht : T ⊆ S) :
    FrameOn T G := fun q hq => h q (ht hq)

noncomputable def frameIso (hn : 2 ≤ n) (hG : PowerRegular S G)
    (h : FrameOn S G) : PowerIso S k where
  iso _ hT ht := frameEquiv hn hT (hG.mono ht) (h.mono ht)
  natural _ _ _ _ _ _ _ := rfl

/-- Linear triviality on the entire quotient, using the extension
of the k-th power of the canonical bundle on the big open. -/
def ExtendedTrivial (n k : ℕ) : Prop :=
  Nonempty (PowerIso (Set.univ : Set (QuotientPoints n)) k)

theorem CanonicalTrivial.extend (hn : 2 ≤ n) (h : CanonicalTrivial n k) :
    ExtendedTrivial n k := by
  obtain ⟨G,hG,h⟩ := h
  exact ⟨frameIso hn (hG.power _) (h.frameOn _)⟩

theorem scalar_one_ne_zero (hn : 2 ≤ n) :
    (1 : scalarRing (Set.univ : Set (QuotientPoints n))) ≠ 0 := by
  obtain ⟨q⟩ := open_point_exists hn
  intro he
  exact one_ne_zero (α := ℂ) (congrArg (fun f => f.val ⟨q.val,Set.mem_univ _⟩) he)

theorem ExtendedTrivial.restrict (hn : 2 ≤ n) (h : ExtendedTrivial n k) :
    CanonicalTrivial n k := by
  obtain ⟨e⟩ := h
  let E := e.iso _ quotientOpen_univ Set.Subset.rfl
  obtain ⟨F,hF,he⟩ := power_rep (E 1)
  have hne : F ≠ 0 := by
    intro h0
    apply (E.map_ne_zero_iff.mpr (scalar_one_ne_zero hn))
    apply Subtype.ext
    funext q
    rw [he,h0]; rfl
  have hr := power_univ.mp hF
  exact ⟨F,hr,hr.nowhere hn hne⟩

theorem extension_iff (hn : 2 ≤ n) (k : ℕ) :
    ExtendedTrivial n k ↔ CanonicalTrivial n k :=
  ⟨ExtendedTrivial.restrict hn, CanonicalTrivial.extend hn⟩

theorem extended_character (hn : 2 ≤ n) (k : ℕ) :
    ExtendedTrivial n k ↔ ∀ g : restricted n, restrictedChi n g ^ k = 1 :=
  (extension_iff hn k).trans (descent_character hn k)

/-- The index computed from the extended canonical powers alone. -/
noncomputable def quotientIndex (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ExtendedTrivial n k}

theorem extended_least (hn : 2 ≤ n) :
    IsLeast {k : ℕ | 0 < k ∧ ExtendedTrivial n k} (index n).toNat := by
  simp only [extension_iff hn]
  exact least_canonical hn

theorem quotient_index (hn : 2 ≤ n) : (quotientIndex n : ℤ) = index n := by
  rw [quotientIndex,(extended_least hn).csInf_eq,Int.toNat_of_nonneg (index_pos hn).le]

theorem quotient_index_least (hn : 2 ≤ n) :
    IsLeast {k : ℕ | 0 < k ∧ ExtendedTrivial n k} (quotientIndex n) := by
  rw [quotientIndex,(extended_least hn).csInf_eq]
  exact extended_least hn

theorem extended_trivial_iff (hn : 2 ≤ n) (k : ℕ) :
    ExtendedTrivial n k ↔ quotientIndex n ∣ k := by
  rw [extension_iff hn,canonical_trivial_iff hn,← quotient_index hn,Int.ofNat_dvd]

end MirrorPeriods.Index
