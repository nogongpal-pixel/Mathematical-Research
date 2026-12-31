module

public import MirrorPeriods.IndexExtra.Products

/-!
# The sheaf dual of the tensor power
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T U : Set (QuotientPoints n)}

abbrev MultiFunctional (S : Set (QuotientPoints n)) (k : ℕ) :=
  MultilinearMap (scalarRing S) (fun _ : Fin k => powerModule S 1) (scalarRing S)

/-- The dual of the tensor power of the canonical sheaf, via its universal
property. Its sections are compatible k-multilinear functionals. -/
structure TensorDual (S : Set (QuotientPoints n)) (k : ℕ) where
  app : ∀ T : Set (QuotientPoints n), QuotientOpen T → T ⊆ S → MultiFunctional T k
  natural : ∀ T U hT hU hTS (hUT : U ⊆ T) (f : FirstFactors T k),
    restrictScalar hUT (app T hT hTS f) =
      app U hU (hUT.trans hTS) (fun i => restrictPower hUT 1 (f i))

noncomputable def TensorDual.restrict (D : TensorDual S k) (ht : T ⊆ S) : TensorDual T k where
  app U hU hu := D.app U hU (hu.trans ht)
  natural _ _ hR hU hr hu := D.natural _ _ hR hU (hr.trans ht) hu

noncomputable def PowerDual.toTensor (hn : 2 ≤ n) (d : PowerDual S k) : TensorDual S k where
  app T hT ht := (d.app T hT ht).compMultilinearMap (tensorProductMap hn T k)
  natural T U hT hU ht hu f := d.natural T U hT hU ht hu (sectionProduct hn f)

theorem TensorDual.ext {D E : TensorDual S k}
    (h : ∀ T hT ht f, D.app T hT ht f = E.app T hT ht f) : D = E := by
  have he : D.app = E.app :=
    funext fun T => funext fun hT => funext fun ht => MultilinearMap.ext (h T hT ht)
  cases D
  cases E
  congr

noncomputable def TensorDual.add (D E : TensorDual S k) : TensorDual S k where
  app T hT ht := D.app T hT ht + E.app T hT ht
  natural := by
    intro T U hT hU ht hu f
    rw [add_apply,map_add,D.natural _ _ _ hU,E.natural _ _ _ hU,
      add_apply]

noncomputable def TensorDual.scale (a : scalarRing S) (D : TensorDual S k) :
    TensorDual S k where
  app T hT ht := restrictScalar ht a • D.app T hT ht
  natural := by
    intro T U hT hU ht hu f
    rw [smul_apply,smul_eq_mul,map_mul,D.natural _ _ _ hU,smul_apply,smul_eq_mul,
      restrict_scalar_comp]

theorem tensor_add (hn : 2 ≤ n) (d e : PowerDual S k) :
    (d.add e).toTensor hn = (d.toTensor hn).add (e.toTensor hn) := rfl

theorem tensor_scale (hn : 2 ≤ n) (a : scalarRing S) (d : PowerDual S k) :
    (d.scale a).toTensor hn = (d.toTensor hn).scale a := rfl

theorem tensor_restrict (hn : 2 ≤ n) (d : PowerDual S k) (ht : T ⊆ S) :
    (d.restrict ht).toTensor hn = (d.toTensor hn).restrict ht := rfl

theorem tensor_apply (hn : 2 ≤ n) (d : PowerDual S k) (hT : QuotientOpen T)
    (ht : T ⊆ S) (f : FirstFactors T k) :
    (d.toTensor hn).app T hT ht f = d.app T hT ht (sectionProduct hn f) := rfl

variable {G : QuotientValues n 1}

theorem multi_frame_ext (hn : 2 ≤ n) (hS : QuotientOpen S) (hG : PowerRegular S G)
    (h : FrameOn S G) {A B : MultiFunctional S k}
    (he : A (fun _ => hG.section) = B (fun _ => hG.section)) : A = B := by
  apply MultilinearMap.ext
  intro f
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice fun i => frameMap_surjective hn hS hG h (f i)
  rw [← funext hc]
  have hA := A.map_smul_univ c (fun _ => hG.section)
  have hB := B.map_smul_univ c (fun _ => hG.section)
  rw [he] at hA
  exact hA.trans hB.symm

noncomputable def tensorFrame (hn : 2 ≤ n) (k : ℕ)
    (hG : PowerRegular S G) (h : FrameOn S G) : PowerIso S k :=
  frameIso hn (power_product hn _ (fun _ => hG)) (h.product k)

theorem tensorFrame_one (hn : 2 ≤ n) (k : ℕ)
    (hG : PowerRegular S G) (h : FrameOn S G) (hT : QuotientOpen T) (ht : T ⊆ S) :
    (tensorFrame hn k hG h).iso T hT ht 1 =
      sectionProduct hn (fun _ : Fin k => (hG.mono ht).section) := by
  apply Subtype.ext
  funext q v
  change (1:ℂ) * formProduct (fun _ : Fin k => G) q.val v = _
  rw [one_mul]; rfl

theorem tensorFrame_eval (hn : 2 ≤ n) (k : ℕ)
    (hG : PowerRegular S G) (h : FrameOn S G) (hT : QuotientOpen T) (ht : T ⊆ S) :
    (tensorFrame hn k hG h).dual.app T hT ht
      (sectionProduct hn (fun _ : Fin k => (hG.mono ht).section)) = 1 := by
  rw [← tensorFrame_one hn k hG h hT ht]
  exact ((tensorFrame hn k hG h).iso T hT ht).symm_apply_apply 1

theorem tensor_surj_of_frame (hn : 2 ≤ n) (hS : QuotientOpen S)
    (hG : PowerRegular S G) (h : FrameOn S G) :
    Function.Surjective (PowerDual.toTensor (S := S) (k := k) hn) := by
  intro D
  let a := D.app S hS Set.Subset.rfl (fun _ => hG.section)
  refine ⟨(tensorFrame hn k hG h).dual.scale a,?_⟩
  apply TensorDual.ext
  intro T hT ht f
  refine DFunLike.congr_fun (multi_frame_ext hn hT (hG.mono ht) (h.mono ht) ?_) f
  rw [tensor_apply]
  change restrictScalar ht a * (tensorFrame hn k hG h).dual.app T hT ht
      (sectionProduct hn (fun _ : Fin k => (hG.mono ht).section)) = _
  rw [tensorFrame_eval,mul_one]
  exact D.natural S T hS hT Set.Subset.rfl ht (fun _ => hG.section)

theorem tensor_inj_of_frame (hn : 2 ≤ n) (hG : PowerRegular S G)
    (h : FrameOn S G) : Function.Injective (PowerDual.toTensor (S := S) (k := k) hn) := by
  intro d e he
  apply PowerDual.ext
  intro T hT ht f
  have hh := congrArg (fun D : TensorDual S k =>
    D.app T hT ht (fun _ => (hG.mono ht).section)) he
  have he' : d.app T hT ht ((tensorFrame hn k hG h).iso T hT ht 1) =
      e.app T hT ht ((tensorFrame hn k hG h).iso T hT ht 1) := by
    rw [tensorFrame_one]
    exact hh
  let E := tensorFrame hn k hG h
  rw [E.decompose hT ht (d.app T hT ht) f,E.decompose hT ht (e.app T hT ht) f,he']

end MirrorPeriods.Index
