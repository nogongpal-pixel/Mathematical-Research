module

public import MirrorPeriods.IndexExtra.Gluing

/-!
# The sheaf dual and evaluation on arbitrary quotient opens
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T U : Set (QuotientPoints n)}

/-- A section of the sheaf dual assigns a module functional to every
smaller open, coherently with restriction. -/
structure PowerDual (S : Set (QuotientPoints n)) (k : ℕ) where
  app : ∀ T : Set (QuotientPoints n), QuotientOpen T → T ⊆ S →
    powerModule T k →ₗ[scalarRing T] scalarRing T
  natural : ∀ T U hT hU hTS (hUT : U ⊆ T) (f : powerModule T k),
    restrictScalar hUT (app T hT hTS f) =
      app U hU (hUT.trans hTS) (restrictPower hUT k f)

noncomputable def PowerDual.restrict (d : PowerDual S k) (h : T ⊆ S) : PowerDual T k where
  app U hU ht := d.app U hU (ht.trans h)
  natural _ _ hR hU hr hu := d.natural _ _ hR hU (hr.trans h) hu

noncomputable def PowerDual.add (d e : PowerDual S k) : PowerDual S k where
  app U hU h := d.app U hU h + e.app U hU h
  natural := by
    intro T U hT hU ht hu f
    rw [LinearMap.add_apply,map_add,d.natural _ _ _ hU,e.natural _ _ _ hU,LinearMap.add_apply]

noncomputable def PowerDual.scale (c : scalarRing S) (d : PowerDual S k) : PowerDual S k where
  app U hU h := restrictScalar h c • d.app U hU h
  natural := by
    intro T U hT hU ht hu f
    rw [LinearMap.smul_apply,smul_eq_mul,map_mul,d.natural _ _ _ hU,LinearMap.smul_apply,
      smul_eq_mul,restrict_scalar_comp]

theorem PowerDual.ext {d e : PowerDual S k}
    (h : ∀ T hT hTS f, d.app T hT hTS f = e.app T hT hTS f) : d = e := by
  have he : d.app = e.app := by
    funext T hT hTS
    exact LinearMap.ext (h T hT hTS)
  cases d
  cases e
  congr

theorem PowerDual.restrict_self (d : PowerDual S k) :
    d.restrict (Set.Subset.rfl : S ⊆ S) = d := rfl

/-- An element of the sheaf double dual. Additivity and homogeneity are
stated on each open with that open's own structure algebra. -/
structure PowerBidual (S : Set (QuotientPoints n)) (k : ℕ) where
  app : ∀ T : Set (QuotientPoints n), QuotientOpen T → T ⊆ S →
    PowerDual T k → scalarRing T
  add : ∀ T hT hTS d e, app T hT hTS (d.add e) = app T hT hTS d + app T hT hTS e
  scale : ∀ T hT hTS c d, app T hT hTS (PowerDual.scale c d) = c * app T hT hTS d
  natural : ∀ T U hT hU hTS (hUT : U ⊆ T) (d : PowerDual T k),
    restrictScalar hUT (app T hT hTS d) =
      app U hU (hUT.trans hTS) (d.restrict hUT)

theorem PowerBidual.ext {B D : PowerBidual S k}
    (h : ∀ T hT hTS d, B.app T hT hTS d = D.app T hT hTS d) : B = D := by
  have he : B.app = D.app :=
    funext fun T => funext fun hT => funext fun ht => funext (h T hT ht)
  cases B
  cases D
  congr

noncomputable def PowerBidual.restrict (B : PowerBidual S k) (h : T ⊆ S) :
    PowerBidual T k where
  app U hU ht := B.app U hU (ht.trans h)
  add U hU ht := B.add U hU (ht.trans h)
  scale U hU ht := B.scale U hU (ht.trans h)
  natural _ _ hR hU hr hu := B.natural _ _ hR hU (hr.trans h) hu

noncomputable def bidualEval (f : powerModule S k) : PowerBidual S k where
  app T hT h d := d.app T hT Set.Subset.rfl (restrictPower h k f)
  add _ _ _ _ _ := rfl
  scale _ _ _ _ _ := rfl
  natural T U hT hU hTS hUT d := d.natural T U hT hU Set.Subset.rfl hUT (restrictPower hTS k f)

theorem bidualEval_restrict (f : powerModule S k) (h : T ⊆ S) :
    (bidualEval f).restrict h = bidualEval (restrictPower h k f) := rfl

theorem PowerBidual.restrict_comp (B : PowerBidual S k) (h : T ⊆ S) (h' : U ⊆ T) :
    (B.restrict h).restrict h' = B.restrict (h'.trans h) := rfl

theorem PowerIso.inverse_natural (E : PowerIso S k) (hT : QuotientOpen T)
    (hU : QuotientOpen U) (ht : T ⊆ S) (hu : U ⊆ T) (f : powerModule T k) :
    restrictScalar hu ((E.iso T hT ht).symm f) =
      (E.iso U hU (hu.trans ht)).symm (restrictPower hu k f) := by
  apply (E.iso U hU (hu.trans ht)).injective
  rw [← E.natural T U hT hU ht hu,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

noncomputable def PowerIso.dual (E : PowerIso S k) : PowerDual S k where
  app T hT ht := (E.iso T hT ht).symm.toLinearMap
  natural _ _ hT hU ht hu := E.inverse_natural hT hU ht hu

noncomputable def PowerIso.generator (E : PowerIso S k) (hS : QuotientOpen S) :
    powerModule S k := E.iso S hS Set.Subset.rfl 1

theorem PowerIso.generator_restrict (E : PowerIso S k)
    (hS : QuotientOpen S) (hT : QuotientOpen T) (ht : T ⊆ S) :
    restrictPower ht k (E.generator hS) = E.iso T hT ht 1 := by
  rw [generator,E.natural S T hS hT Set.Subset.rfl ht,map_one]

theorem PowerIso.linear (E : PowerIso S k) (hT : QuotientOpen T) (ht : T ⊆ S)
    (d : powerModule T k →ₗ[scalarRing T] scalarRing T) (a : scalarRing T) :
    d (E.iso T hT ht a) = a * d (E.iso T hT ht 1) := by
  let L := d.comp (E.iso T hT ht).toLinearMap
  change L a = a * L 1
  exact (congrArg L (mul_one a).symm).trans (L.map_smul a 1)

theorem PowerIso.decompose (E : PowerIso S k) (hT : QuotientOpen T)
    (ht : T ⊆ S) (d : powerModule T k →ₗ[scalarRing T] scalarRing T)
    (f : powerModule T k) :
    d f = d (E.iso T hT ht 1) * E.dual.app T hT ht f := by
  obtain ⟨a,rfl⟩ := (E.iso T hT ht).surjective f
  change _ = d _ * (E.iso T hT ht).symm (E.iso T hT ht a)
  rw [E.linear,LinearEquiv.symm_apply_apply,mul_comm]

theorem PowerIso.dual_decompose (E : PowerIso S k) (hS : QuotientOpen S)
    (d : PowerDual S k) :
    d = PowerDual.scale (d.app S hS Set.Subset.rfl (E.generator hS)) E.dual := by
  apply PowerDual.ext
  intro T hT ht f
  change _ = restrictScalar ht (d.app S hS Set.Subset.rfl (E.generator hS)) *
    E.dual.app T hT ht f
  rw [d.natural _ _ _ hT,E.generator_restrict hS hT]
  exact E.decompose hT ht _ f

theorem PowerIso.bidual_injective (E : PowerIso S k) (hS : QuotientOpen S) :
    Function.Injective (bidualEval (S := S) (k := k)) := by
  intro f g h
  apply (E.iso S hS Set.Subset.rfl).symm.injective
  exact congrArg (fun B => B.app S hS Set.Subset.rfl E.dual) h

noncomputable def PowerIso.restrict (E : PowerIso S k) (ht : T ⊆ S) : PowerIso T k where
  iso U hU hu := E.iso U hU (hu.trans ht)
  natural _ _ hU hV hu hv := E.natural _ _ hU hV (hu.trans ht) hv

theorem PowerIso.bidual_value (E : PowerIso S k) (hS : QuotientOpen S)
    (B : PowerBidual S k) (d : PowerDual S k) :
    B.app S hS Set.Subset.rfl d =
      d.app S hS Set.Subset.rfl
        (E.iso S hS Set.Subset.rfl (B.app S hS Set.Subset.rfl E.dual)) := by
  have he := congrArg (B.app S hS Set.Subset.rfl) (E.dual_decompose hS d)
  rw [B.scale] at he
  rw [he,E.linear,mul_comm]; rfl

theorem PowerIso.bidual_surjective (E : PowerIso S k) (hS : QuotientOpen S) :
    Function.Surjective (bidualEval (S := S) (k := k)) := by
  intro B
  refine ⟨E.iso S hS Set.Subset.rfl (B.app S hS Set.Subset.rfl E.dual),?_⟩
  apply PowerBidual.ext
  intro T hT ht d
  change d.app T hT Set.Subset.rfl (restrictPower ht k
    (E.iso S hS Set.Subset.rfl (B.app S hS Set.Subset.rfl E.dual))) =
      B.app T hT ht d
  rw [E.natural S T hS hT _ ht,B.natural S T hS hT _ ht]
  exact ((E.restrict ht).bidual_value hT (B.restrict ht) d).symm

end MirrorPeriods.Index
